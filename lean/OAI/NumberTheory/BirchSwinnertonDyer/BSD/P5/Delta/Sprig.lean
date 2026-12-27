module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pond
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Bell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Tent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Trays
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Restrict.Concord
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Estimates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Below

/-!
# Growing the spare spoke

When reading a pond removal we need access to time sectors measuring
the center **relative to the spare**. We'll augment stars with
an extra leaf at the spare; it should have a spoke of mass arbitrarily
close to critical, yet very thin (so the critical spare pin still works),
and also short at p.

Here is the geometry. We'll use monochromatic spokes. This is a variant
of the contact test in `OAI/NumberTheory/BirchSwinnertonDyer/BSD/P3/Recovery/Contact/Contact.lean`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P5.Delta

open P4 P3.Stars P2 Guard
variable {s : Setting}

/-- A full spoke furnishing access to the spare. -/
structure Sprig (s : Setting) where
  n : ℝ
  w : Window
  buys : Spoke.Buys (fun _ => w) s.v (-s.R.b) (-n)
  short : ShortWind s.k.l (fun _ : P2.GQ => w)
  clock : ℤ
  interval (t) : 0 < w t → -(t:ℝ) + clock * s.k.l ∈ Set.Ico 0 s.k.l

section Growing
open Filter Real
/-- Contact through a thin spoke fixed to one clock cycle. -/
private lemma buys {n H t : ℝ} (w : Window) (hn : 0 ≤ n) (hH : 0 ≤ H)
    (lo : ∀ x, w x ≤ H)
    (span : ∀ x, 0 < w x → x ∈ Set.Ioo t (t+s.k.l))
    (h : exp (-t) * n + H * s.k.l ≤ s.R.b) :
    Spoke.Buys (fun _ => w) s.v (-s.R.b) (-n) := by
  apply (Spoke.buys_neg s.R.b_pos.le hn).mpr
  let p : Profile := (Spoke.seam (fun _ => w)).transpose.toProfile
  have eq (x) : TimeType.R x * p x = w (-x.t) := by
    unfold p
    rw [Seam.toProfile_transpose, Profile.transpose_apply,
      TimeType.R, mul_inv_cancel_left₀ (exp_pos _).ne', Spoke.seam_toProfile, Spoke.profile, dite_eq_left (Spoke.Valid.const w)]
    rfl
  have spos (x) (hx : 0 < p x) : -x.t ∈ Set.Ioo t (t+s.k.l) :=
    span _ (eq x ▸ mul_pos (exp_pos _) hx)
  obtain ⟨F,pF⟩ := p.level
  refine ⟨F, smul_nonneg s.R.b_pos.le (Pole.atBase_nonneg _), (Pole.isPin_atBase _).smul _,
    ⟨pF,.zero _,.zero _⟩, ⟨.zero,(Pole.atLevel_atBase ..).smul _,.zero _⟩,
    (Pole.atLevel_atBase ..).smul _, ?_⟩
  intro v
  classical
  rw [Pole.down_smul,Pole.down_atBase]
  split
  next e =>
    rw [mul_one]
    cases v with
    | infinite v => cases e
    | finite v =>
      have pe : period v = s.k.l := by
        rw [Place.below,v.below_rat] at e
        exact congrArg (fun p : Nat.Primes => Real.log p) (Place.finite.inj e)
      refine (cost_fin_count_pin (p := p) (m := 1) (exp_pos (-t)).le hn hH ?_ ?_ ?_ ?_).trans
        (ENNReal.ofReal_le_ofReal (by simpa only [pe, Nat.cast_one, mul_one]))
      · intro g
        rw [Pole.down_smul,Pole.down_atBase,Place.below_smul,ite_eq_left e,mul_one]
      · exact fun x hx => exp_le_exp.mpr (by linarith [(spos x hx).1])
      · intro x
        rw [eq x]
        exact lo _
      · intro x y hx hy
        rw [pe,Nat.cast_one,one_mul]
        linarith [(spos x hx).2,(spos y hy).1]
  next e =>
    rw [cost_zero_pin]; exact zero_le
    intro x _
    rw [Pole.down_smul,Pole.down_atBase,Place.below_smul,ite_eq_right e]
    simp

/-- A spare leaf of almost critical mass. -/
lemma grows {n b : ℝ} (hn : 0 ≤ n) (hb : b < s.R.b) :
    ∃ sp : Sprig s, sp.n = n ∧ b < sp.w.mass := by
  obtain ⟨H,lH,uH⟩ := exists_between
    ((div_lt_div_iff_of_pos_right s.k.pos).mpr (max_lt hb s.R.b_pos))
  have hH : 0 < H := (div_nonneg (le_max_right ..) s.k.pos.le).trans_lt lH
  rw [div_lt_iff₀ s.k.pos,mul_comm, ← div_lt_iff₀ hH] at lH
  obtain ⟨L,lL,uL⟩ := exists_between lH
  have hL : 0 < L := (div_nonneg (le_max_right ..) hH.le).trans_lt lL

  rw [lt_div_iff₀ s.k.pos] at uH
  have h := ((tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const s.k.pos)).mul_const n).add_const (H*s.k.l)
  rw [zero_mul,zero_add] at h
  obtain ⟨d,hd⟩ := (h.eventually (ge_mem_nhds uH)).exists
  let t := (d : ℝ) * s.k.l

  let δ := (s.k.l - L) / 4
  have hδ : 0 < δ := by unfold δ; linarith
  let a := t + δ
  let hnn : NNReal := ⟨H,hH.le⟩
  let w := hnn • Window.plateau a (a+L) δ
  have pos x (hx : 0 < w x) : x ∈ Set.Ioo t (a+L+δ) := by
    have e := (Window.plateau_pos hδ).mp (pos_of_mul_pos_right hx hH.le)
    simpa [a] using e
  have hi : a+L+δ < t + s.k.l := by unfold a δ; linarith
  refine ⟨⟨n,w,buys w hn hH.le ?_ (t:=t) ?_ hd,
    ⟨t,a+L+δ,by linarith,fun _ x hx => ⟨(pos x hx).1.le,(pos x hx).2.le⟩⟩,d+1,?_⟩,rfl,?_⟩
  · exact fun x => mul_le_of_le_one_right hH.le (Window.plateau_le_one ..)
  · exact fun x hx => ⟨(pos x hx).1,(pos x hx).2.trans hi⟩
  · intro x hx
    obtain ⟨_,_⟩ := pos x hx
    unfold t at *
    push_cast
    constructor <;> linarith
  · rw [div_lt_iff₀ hH] at lL
    have p : (a+L-a) * H ≤ w.mass := by
      refine w.area_le_mass (by linarith) (fun x hx => ?_)
      change _ ≤ H * _
      rw [Window.plateau_one hδ ⟨hx.1.le,hx.2.le⟩,mul_one]
    rw [add_sub_cancel_left] at p
    exact ((le_max_left ..).trans_lt lL).trans_le p
end Growing

namespace Venue
variable (S T : Venue s.k) (sp : Sprig s)

abbrev coast : s.C.Coast :=
  ⟨S.toAster,(s.C.stars_valid _).mpr S.live⟩

abbrev Outside := s.k.o ∉ S.face

@[instance_reducible] def plus : Venue s.k where
  face := S.whole
  root := S.root
  root_mem := S.sub_whole S.root_mem
  wind i _ := if i = s.k.o then sp.w else S.wind i ()
  n := S.n
  live := S.active.subset

lemma plus_face : (S.plus sp).face = S.whole := rfl

lemma plus_has : s.k.o ∈ (S.plus sp).face := S.spare_mem

lemma plus_whole : (S.plus sp).whole = S.whole :=
  s.k.active_of_mem S.spare_mem

lemma plus_window (i) :
    (S.plus sp).coast.wind i = if i = s.k.o then sp.w else S.coast.wind i := rfl

lemma plus_window_o : (S.plus sp).coast.wind s.k.o = sp.w := ite_eq_left rfl

lemma plus_spoke :
    (S.plus sp).base.star.spoke s.k.o = fun _ => sp.w :=
  funext (fun _ => S.plus_window_o sp)

lemma plus_leaf (hs : S.Outside) : (S.plus sp).Leaf s.k.o :=
  ⟨S.plus_has sp,(ne_of_mem_of_not_mem S.root_mem hs).symm⟩

lemma plus_short (h : (S.prim 0).ShortAt s.p) : ((S.plus sp).prim 0).ShortAt s.p := by
  intro i hi
  change ShortWind s.k.l ((S.plus sp).base.star.spoke i)
  obtain ⟨m,n⟩ := ((S.plus sp).prim 0).mem_leaves.mp hi
  by_cases e : i = s.k.o
  · rw [e,plus_spoke]
    exact sp.short
  rw [show (S.plus sp).base.star.spoke i = S.base.star.spoke i from funext (fun _ => ite_eq_right e)]
  exact h i ((S.prim 0).mem_leaves.mpr ⟨(s.k.active_iff.mp m).resolve_left e,n⟩)

lemma plus_graft (hs : S.Outside) :
    S.coast.Graft (S.plus sp).coast s.k.o :=
  ⟨hs,rfl,rfl,fun _ hi => ite_eq_right (ne_of_mem_of_not_mem hi.1 hs)⟩

lemma plus_restrict (hs : S.Outside) :
    (S.prim 0).Restrict ((S.plus sp).prim 0) :=
  ⟨(Aster.uniform_le ..).mpr (S.plus_graft sp hs).le,rfl,rfl,le_rfl⟩

lemma plus_buys (e : sp.n = S.rim) :
    ((S.plus sp).base.star.spoke s.k.o).Buys s.v (-s.R.b) (-((S.plus sp).rim : ℝ)) := by
  change Spoke.Buys _ _ _ (-(S.rim : ℝ))
  rw [plus_spoke, ← e]
  exact sp.buys

/-- A covered removal with the spare outside on both ends lifts to
a covered removal with the sprig on both ends. -/
lemma plus_cover {j r} {w} (cov : S.coast.Cover T.coast j r w)
    (hs : S.Outside) (ht : T.Outside) :
    (S.plus sp).coast.Cover (T.plus sp).coast j r w := by
  have nj := ne_of_mem_of_not_mem cov.leaf.1 ht
  have nr := ne_of_mem_of_not_mem cov.attach hs
  refine ⟨⟨?_,?_,cov.center,?_⟩, S.sub_whole cov.attach, ?_, ?_⟩
  · exact fun e => cov.fresh ((s.k.active_iff.mp e).resolve_left nj)
  · change insert s.k.o T.coast.face = insert j (insert s.k.o S.coast.face)
    rw [cov.face,Finset.insert_comm]
  · rintro i ⟨m,n⟩
    rw [plus_window,plus_window]
    split
    · rfl
    · next e => exact cov.wind ⟨(s.k.active_iff.mp m).resolve_left e,n⟩
  · rw [plus_window,ite_eq_right nj]
    exact cov.atCenter
  · rw [plus_window,plus_window,ite_eq_right nj,ite_eq_right nr]
    exact cov.atLeaf

abbrev densityFactor :=
  ∏ i ∈ S.coast.face.erase S.coast.center, (S.coast.wind i).mass / s.R.b

lemma plus_ratio (hs : S.Outside) :
    (S.plus sp).densityFactor = (sp.w.mass / s.R.b) * S.densityFactor := by
  have g := S.plus_graft sp hs
  unfold densityFactor
  rw [g.face, g.center, Finset.erase_insert_of_ne (ne_of_mem_of_not_mem S.coast.mem g.fresh).symm,
    Finset.prod_insert (mt (Finset.mem_of_mem_erase) g.fresh), S.plus_window_o]
  refine congrArg (_ * ·) (Finset.prod_congr rfl (fun i hi => ?_))
  rw [g.wind (Finset.mem_erase.mp hi).symm]

end Venue

end BSD.P5.Delta

/-!
## Reading after sprig augmentation

Passage adding a sprig is pond restriction.
-/

namespace BSD.P5.Delta

open _root_.CategoryTheory CategoryTheory P4
variable {s : Setting}

/-- Passing to the augmented venue by restriction. -/
abbrev Venue.jump (S : Venue s.k) (sp : Sprig s) : S.pin 0 ⟶ (S.plus sp).pin 0 :=
  (S.coat 0).res ((S.plus sp).coat 0)

namespace Venue

variable (S : Venue s.k) (sp : Sprig s)

abbrev leap : S.drum ⟶ (S.plus sp).drum :=
  (Wallet.add s.W).map (S.jump sp)

/-- Reading the jump as a pond step. -/
theorem sound_leap (hs : S.Outside) :
    Sounds (S:=S) (T:=S.plus sp) ((s.C.pond s.Y).arr (S.plus_graft sp hs).le :) (S.leap sp) := by
  let via : S.base.Via (S.plus sp).base := s.C.rock_via (S.plus_graft sp hs).le
  show Sounds (S.valid.ferry (S.plus sp).valid via s.Y) _
  have r := S.valid.rep_ferry (S.plus sp).valid via (A := s.Y) (q := 0)
      (.inl (P3.Stars.Aster.canSwitch_same rfl le_rfl))
  have fits := (S.plus_restrict sp hs).fits (S.valid_prim 0) ((S.plus sp).valid_prim 0) s.v
  exact ⟨r.allows.mpr (fits.refl _), r.allows.mpr (fits.refl _), (r.band_zero_app ..).trans
    (congrArg (Shore.rat s.R).map
      ((S.plus_restrict sp hs).res_app (S.valid_prim 0) ((S.plus sp).valid_prim 0) s.v (0:ℤ) S.rim))⟩

end Venue

/-!
## Sector readout

The extra spoke lies in a single known winding, hence a root bin of
the relative phases is read by an actual time sector.
-/

namespace Venue
variable {S : Venue s.k} {sp : Sprig s} {m : ℝ → ℤ} {r : s.k.Sky}

lemma plus_theta (hs : S.Outside) (h : s.k.Meets (S.plus sp).toAster m r) :
    s.k.time m r S.root - s.k.time m r s.k.o =
      s.k.theta S.root r - sp.clock * s.k.l := by
  have v : s.k.time m r S.root - s.k.time m r s.k.o + sp.clock * s.k.l ∈ Set.Ico 0 s.k.l := by
    rw [← neg_sub]
    refine sp.interval _ ?_
    rw [← S.plus_window_o sp]
    exact h s.k.o (S.plus_leaf sp hs)
  obtain ⟨t₁,t₂⟩ := s.k.theta_mem S.root r
  obtain ⟨v₁,v₂⟩ := v
  rw [s.k.sub_time, s.k.theta_o, sub_zero] at *
  have e : m S.root - m s.k.o = -sp.clock :=
    s.k.unique (x := s.k.theta S.root r) (by
      rw [abs_lt,Int.cast_neg]
      constructor <;> linarith only [t₁,t₂,v₁,v₂])
  rw [e,Int.cast_neg]
  ring

variable (sp)

/-- Root-time bin relative to spare — as a phase event. -/
def token (k : Schedule ℝ) (i : ℝ) (x : k.Bin) : Set k.Sky :=
  k.theta i ⁻¹' k.range x

lemma measurable_token (k : Schedule ℝ) (i x) : MeasurableSet (token k i x) :=
  k.measurable_theta i measurableSet_Ico

/-- Root-time bin as an actual sector when accompanied by sprig. -/
def paper (i : ℝ) (x : s.k.Bin) : Set (ℝ → ℝ) :=
  {t | t i - t s.k.o ∈ Set.Ico
    (s.k.base x - sp.clock * s.k.l) (s.k.top x - sp.clock * s.k.l)}

lemma plus_sector (S : Venue s.k) (x) : IsSector (S.plus sp).face (paper sp S.root x) :=
  .Ico (S.plus sp).root_mem (S.plus_has sp) _ _

lemma plus_read (hs : S.Outside) (x) (h : s.k.Meets (S.plus sp).toAster m r) :
    s.k.time m r ∈ paper sp S.root x ↔ r ∈ token s.k S.root x := by
  simp only [paper, Set.mem_ofPred, Set.mem_Ico, plus_theta hs h, sub_le_sub_iff_right, sub_lt_sub_iff_right]
  rfl

end Venue

end BSD.P5.Delta

end OAI.NumberTheory.BirchSwinnertonDyer
