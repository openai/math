module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.End
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Light

/-!
# Actions in a window

A window on a Fabric is the quotient between `d` and `d - e t` for an ordered
family of effective cuts indexed by nonnegative reals. Scalar actions on these
windows extend to any slot whose denominator contains the window's.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP
open Function Studio DC Local
variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable (F : Fabric R D) (e : ℝ →+o D) {p : ℕ} [Fact p.Prime]
variable {K L : Set D} {a b c d : D} {s t : ℝ}

namespace Studio.Fabric

omit [IsOrderedAddMonoid D] in
theorem den_induction {K : Set D} {d : D} (P : F.A → Prop)
    (gen : ∀ c ∈ K, 0 ≤ c → ∀ x ∈ (F.w (d - c)).space, P x)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (x) (hx : x ∈ (F.den K d).space) : P x := by
  simp only [den, Sub.iSup_space] at hx
  refine Submodule.iSup_induction (motive := P) _ hx ?_ zero add
  intro c y hy
  refine Submodule.iSup_induction (motive := P) _ hy ?_ zero add
  intro hc z hz
  exact Submodule.iSup_induction (motive := P) _ hz (gen c hc) zero add

omit [IsOrderedAddMonoid D] in
theorem To.diamond {F : Fabric R D} {M N : Set D}
    (h : F.To K a L b) (i : F.To L b M c)
    (j : F.To K a N d) (k : F.To N d M c) (x : F.slot K a) :
    i.map.f (h.map.f x) = k.map.f (j.map.f x) := by
  rw [To.map_trans, To.map_trans]

omit [IsOrderedAddMonoid D] in
theorem To.same_surj {F : Fabric R D} (h : F.To K d L d) : Surjective h.map.f := by
  intro x
  obtain ⟨x,rfl⟩ := F.rf_surj L d x
  exact ⟨(F.rf K d).f x,rfl⟩

theorem To.ker_induction {F : Fabric R D} (h : F.To K d L d) (P : F.slot K d → Prop)
    (gen : ∀ c ∈ L, ∀ hn : 0 ≤ c, ∀ x, P ((F.up K (sub_le_self d hn)).f x))
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (x) (hx : h.map.f x = 0) : P x := by
  obtain ⟨x,rfl⟩ := F.rf_surj K d x
  rw [To.map_rf, rf_zero] at hx
  suffices ∃ g : (x : F.A) ∈ (F.w d).space, P ((F.rf K d).f ⟨x,g⟩) from this.2
  refine F.den_induction (fun y => ∃ g, P ((F.rf K d).f ⟨y,g⟩)) ?_ ?_ ?_ _ hx
  · intro c hc hn y hy
    exact ⟨F.mono (sub_le_self d hn) hy,
      gen c hc hn ((F.rf K _).f ⟨y,hy⟩)⟩
  · exact ⟨Submodule.zero_mem _, show P ((F.rf K d).f 0) by simpa⟩
  · rintro y z ⟨g,hy⟩ ⟨i,hz⟩
    refine ⟨Submodule.add_mem _ g i, ?_⟩
    change P ((F.rf K d).f (⟨y,g⟩ + ⟨z,i⟩))
    rw [map_add]
    exact add _ _ hy hz

theorem To.ker_gen {F : Fabric R D} (h : F.To K d L d) (hc : c ∈ L) (hn : 0 ≤ c)
    (x : F.slot K (d-c)) : h.map.f ((F.up K (sub_le_self d hn)).f x) = 0 := by
  obtain ⟨x,rfl⟩ := F.rf_surj K _ x
  rw [up_rf, To.map_rf, rf_zero]
  exact F.le_den hc hn d x.property

section
omit [IsOrderedAddMonoid D]

/-- Slot reads inside a window. -/
def Seen (K : Set D) (d : D) : Prop :=
  ∃ t, 0 ≤ t ∧ F.w (d - e t) ≤ F.den K d

theorem seen_of_mem (ht : 0 ≤ t) (hm : e t ∈ K) : F.Seen e K d :=
  ⟨_,ht,F.le_den hm (map_nonneg e ht) _⟩

theorem seen_insert (ht : 0 ≤ t) : F.Seen e (insert (e t) K) d :=
  F.seen_of_mem e ht (Set.mem_insert ..)

theorem seen_win (ht : 0 ≤ t) : F.Seen e {e t} d :=
  F.seen_of_mem e ht (Set.mem_singleton ..)

theorem seen_iff : F.Seen e K d ↔ ∃ t, 0 ≤ t ∧ F.To {e t} d K d :=
  exists_congr fun t => and_congr_right fun ht => by
    rw [← F.den_singleton (map_nonneg e ht)]
    exact ⟨fun h => ⟨le_rfl,h⟩,To.den⟩

end

theorem shortenTo (K : Set D) (d : D) (hs : 0 ≤ s) (hle : s ≤ t) :
    F.To (insert (e t) K) d (insert (e s) K) d := by
  refine ⟨le_rfl,?_⟩
  rw [F.den_insert (map_nonneg e hs), F.den_insert (map_nonneg e (hs.trans hle))]
  exact sup_le_sup_right (F.mono (sub_le_sub_left (e.monotone' hle) _)) _

theorem winShortTo (d : D) (hs : 0 ≤ s) (hle : s ≤ t) :
    F.To {e t} d {e s} d := by simpa using F.shortenTo e ∅ d hs hle

def winShort (d : D) (hs : 0 ≤ s) (hle : s ≤ t) :
    F.slot {e t} d ⟶d F.slot {e s} d :=
  (F.winShortTo e d hs hle).map

def RadReg (K : Set D) : Prop :=
  ∀ d (t : ℝ) (ht : 0 ≤ t), Injective
    (F.up K (show d ≤ d + e t from le_add_of_nonneg_right (map_nonneg e ht))).f

theorem radReg_iff : F.RadReg e K ↔ ∀ t, 0 ≤ t → F.Monic K (e t) := by
  constructor
  · intro h t ht
    refine ⟨map_nonneg e ht, fun d => ?_⟩
    suffices ∀ c (i : d - e t ≤ c), c = (d - e t) + e t → Injective (F.up K i).f from
      this d _ (by simp)
    rintro _ i rfl
    exact h _ t ht
  · exact fun h d t ht => (h t ht).inj_add d

theorem radReg_empty : F.RadReg e ∅ :=
  (F.radReg_iff e).mpr fun _ h => F.monic_empty (map_nonneg e h)

theorem RadReg.monic {F : Fabric R D} {e} (h : F.RadReg e K) (ht : 0 ≤ t) :
    F.Monic K (e t) := (F.radReg_iff e).mp h t ht

end Studio.Fabric

namespace Local
/-- The light scalar action in slots seen from a radial direction. -/
structure Lit (p : ℕ) [Fact p.Prime] (F : Fabric R D) (e : ℝ →+o D) where
  act : ∀ {K d}, F.Seen e K d → Light p →+* DC.End (F.slot K d)
  natural : ∀ {K d L c} (src : F.Seen e K d) (tgt : F.Seen e L c)
    (_hd : d ≤ c) (h : F.To K d L c) (a : Light p) (x : F.slot K d),
      h.map.f ((act src a).f x) = (act tgt a).f (h.map.f x)

variable {F e}
namespace Lit
def Comm {e' : ℝ →+o D} (l : Lit p F e) (m : Lit p F e') : Prop :=
  ∀ {K d} (s : F.Seen e K d) (t : F.Seen e' K d) (a b : Light p),
    Commute (l.act s a) (m.act t b)

/-- Action restricted to windows. -/
def win (l : Lit p F e) (d : D) {t : ℝ} (ht : 0 ≤ t) :
    Light p →+* DC.End (F.slot {e t} d) :=
  l.act (F.seen_win e ht)

/-- Depth bounds for windows. -/
structure Speed (l : Lit p F e) : Prop where
  send (d : D) (U : Sector p) (b : TiltO p) (hb : b ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) (hu : ∀ x : Ray p, x ∈ U → t ≤ x.h * tv b) :
    l.win d ht (U.ind * Light.teich b) = 0
  ker (d : D) (U : Sector p) (b : TiltO p) (hb : b ≠ 0)
    {s t : ℝ} (hs : 0 ≤ s) (hle : s ≤ t)
    (hu : ∀ x : Ray p, x ∈ U → x.h * tv b ≤ t - s)
    (x : F.slot {e t} d)
    (hx : (l.win d (hs.trans hle) (Light.teich b)).f x = 0) :
    (l.win d hs U.ind).f ((F.winShort e d hs hle).f x) = 0
  image (d : D) (U : Sector p) (b : TiltO p) (hb : b ≠ 0)
    {s t : ℝ} (hs : 0 ≤ s) (hle : s ≤ t)
    (hu : ∀ x : Ray p, x ∈ U → x.h * tv b ≤ s)
    (x : F.slot {e t} d)
    (hx : (F.winShort e d hs hle).f x = 0) :
    ∃ y, (l.win d (hs.trans hle) (Light.teich b)).f y =
      (l.win d (hs.trans hle) U.ind).f x

end Lit

/-- Supplying window actions suffices to define a lit. -/
structure Window (p : ℕ) [Fact p.Prime] (F : Fabric R D) (e : ℝ →+o D) where
  win : ∀ (d : D) {t : ℝ}, 0 ≤ t → (Light p →+* DC.End (F.slot {e t} d))
  up : ∀ {d c : D} (h : d ≤ c) {t : ℝ} (ht : 0 ≤ t)
    (a : Light p) (x : F.slot {e t} d),
    (F.up {e t} h).f ((win d ht a).f x) = (win c ht a).f ((F.up {e t} h).f x)
  short : ∀ (d : D) {s t : ℝ} (hs : 0 ≤ s) (hle : s ≤ t)
    (a : Light p) (x : F.slot {e t} d),
    (F.winShort e d hs hle).f ((win d (hs.trans hle) a).f x) =
      (win d hs a).f ((F.winShort e d hs hle).f x)

namespace Window

variable (w : Window p F e)

def Desc (K : Set D) (d : D) (φ : Light p →+* DC.End (F.slot K d))
    {t} (ht : 0 ≤ t) (h : F.To {e t} d K d) : Prop :=
  ∀ a x, (φ a).f (h.map.f x) = h.map.f ((w.win d ht a).f x)

theorem lift_desc (ht : 0 ≤ t) (h : F.To {e t} d K d) :
    ∃ φ, w.Desc K d φ ht h := by
  refine h.map.exists_descAction h.same_surj (w.win d ht) ?_
  intro a x hx
  refine h.ker_induction (fun y => h.map.f ((w.win d ht a).f y) = 0) ?_ (by simp) ?_ x hx
  · intro c hc hn z
    rw [← w.up]
    exact h.ker_gen hc hn _
  · intro _ _ h1 h2; simp [h1,h2]

theorem desc_iff {φ} (hs : 0 ≤ s) (hle : s ≤ t) (h : F.To {e s} d K d) :
    w.Desc K d φ hs h ↔
    w.Desc K d φ (hs.trans hle) ((F.winShortTo e d hs hle).trans h) := by
  have nat (a : Light p) (x) :
      (F.winShortTo e d hs hle).map.f ((w.win d (hs.trans hle) a).f x) =
      (w.win d hs a).f ((F.winShortTo e d hs hle).map.f x) :=
    w.short d hs hle a x
  constructor
  · intro g a x
    rw [← (F.winShortTo e d hs hle).map_trans h, ← (F.winShortTo e d hs hle).map_trans h, nat]
    apply g
  · intro g a y
    obtain ⟨x,rfl⟩ := (F.winShortTo e d hs hle).same_surj y
    rw [← nat, Fabric.To.map_trans, Fabric.To.map_trans]
    apply g

theorem can_desc (h : F.Seen e K d) :
    ∃ φ, ∀ {t} (ht : 0 ≤ t) (h : F.To {e t} d K d), w.Desc K d φ ht h := by
  obtain ⟨s,hs,i⟩ := (F.seen_iff e).mp h
  obtain ⟨φ,hφ⟩ := w.lift_desc hs i
  refine ⟨φ,fun {t} ht j => ?_⟩
  rcases le_total s t with h|h
  · exact (w.desc_iff hs h i).mp hφ
  · exact (w.desc_iff ht h j).mpr hφ

def lit : Lit p F e where
  act h := (w.can_desc h).choose
  natural := by
    intro K d L c src tgt hd g a x
    obtain ⟨s,hs,i⟩ := (F.seen_iff e).mp src
    obtain ⟨t,ht,j⟩ := (F.seen_iff e).mp tgt
    have k := (F.winShortTo e d hs (le_max_left _ t)).trans i
    have l := (F.winShortTo e c ht (le_max_right s _)).trans j
    obtain ⟨y,rfl⟩ := k.same_surj x
    have h : 0 ≤ max s t := le_max_of_le_left hs
    have dg := k.diamond g (F.to_up _ hd) l
    rw [(w.can_desc src).choose_spec h k, dg, dg, (w.can_desc tgt).choose_spec h l]
    exact congrArg _ (w.up hd h a y)

theorem lit_win (d : D) (ht : 0 ≤ t) : w.lit.win d ht = w.win d ht := by
  ext a x
  have h := (w.can_desc (F.seen_win (d:=d) e ht)).choose_spec ht (.refl ..) a x
  rw [Fabric.To.map_self,Fabric.To.map_self] at h
  exact h

end Window

namespace Lit

theorem up (l : Lit p F e) (src : F.Seen e K d) (tgt : F.Seen e K c)
    (h : d ≤ c) (a) (x : F.slot K d) :
    (F.up K h).f ((l.act src a).f x) = (l.act tgt a).f ((F.up K h).f x) :=
  l.natural src tgt h (F.to_up K h) _ _

omit [IsOrderedAddMonoid D] in
theorem res (l : Lit p F e) (src : F.Seen e K d) (tgt : F.Seen e L d)
    (h : K ⊆ L) (a) (x : F.slot K d) :
    (F.res h d).f ((l.act src a).f x) = (l.act tgt a).f ((F.res h d).f x) :=
  l.natural src tgt le_rfl (F.to_res h d) _ _

def window (l : Lit p F e) : Window p F e where
  win := l.win
  up h _ ht := l.up (F.seen_win e ht) (F.seen_win e ht) h
  short d _ _ hs hle :=
    l.natural (F.seen_win e (hs.trans hle)) (F.seen_win e hs) le_rfl (F.winShortTo e d hs hle)

omit [IsOrderedAddMonoid D] in
theorem ext_win {l m : Lit p F e}
    (eq : ∀ d {t} (ht : 0 ≤ t), l.win d ht = m.win d ht) : l = m := by
  have : @act _ _ _ _ _ _ _ _ _ l = @act _ _ _ _ _ _ _ _ _ m := by
    funext K d h
    ext a x
    obtain ⟨t,ht,i⟩ := (F.seen_iff e).mp h
    obtain ⟨y,rfl⟩ := i.same_surj x
    have h' := F.seen_win (d:=d) e ht
    rw [← l.natural h' h le_rfl i, ← m.natural h' h le_rfl i,
      show l.act h' = m.act h' from eq d ht]
  cases l; cases m; cases this; rfl

omit [IsOrderedAddMonoid D] in
theorem Comm.refl (l : Lit p F e) : l.Comm l :=
  fun s _ a b => (Commute.all a b).map (l.act s)

variable {e' : ℝ →+o D} {l : Lit p F e} {m : Lit p F e'}

omit [IsOrderedAddMonoid D] in
theorem Comm.symm (h : l.Comm m) : m.Comm l :=
  fun t s a b => (h s t b a).symm

/-- Test commutation on pairs of equal radius windows. -/
theorem comm_test
    (h : ∀ (d : D) {t : ℝ} (_ht : 0 ≤ t)
      (s : F.Seen e {e t,e' t} d) (s' : F.Seen e' {e t,e' t} d) (a b : Light p),
      Commute (l.act s a) (m.act s' b)) : l.Comm m := by
  intro K d src tgt a b
  obtain ⟨s,hs,i⟩ := _root_.id src
  obtain ⟨t,ht,j⟩ := _root_.id tgt
  let u := max s t
  have hu : 0 ≤ u := le_max_of_le_left hs
  let P : Set D := {e u,e' u}
  have k : F.To P d K d := by
    refine ⟨le_rfl,F.den_le ?_⟩
    rintro x (rfl|rfl) _
    · exact (F.mono (sub_le_sub_left (e.monotone' (le_max_left s t)) _)).trans i
    · exact (F.mono (sub_le_sub_left (e'.monotone' (le_max_right s t)) _)).trans j
  have hp : F.Seen e P d := F.seen_insert e hu
  have hp' : F.Seen e' P d := F.seen_of_mem e' hu (by simp [P])
  unfold Commute SemiconjBy
  ext x
  obtain ⟨y,rfl⟩ := k.same_surj x
  simp only [Hom.mul_f, LinearMap.comp_apply,
    ← l.natural hp src le_rfl k, ← m.natural hp' tgt le_rfl k]
  exact congrArg (fun f : End (F.slot P d) => k.map.f (f.f y)) (h d hu hp hp' a b)
