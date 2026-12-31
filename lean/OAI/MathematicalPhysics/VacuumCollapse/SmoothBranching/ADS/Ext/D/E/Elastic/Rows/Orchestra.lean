module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Rows.Concert
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Symbol.Glyph

/-!
# Schur data for the stencil

F.D5. Instantiate the pocket minor problem. High slots are the high
parts of missing data (first normal jet zero); low slots are on base
space, including the stress components. The family runs over rooms:
specializations in any zoom, with coefficient prices and other
hypotheses. Two uses of singing:

* On single packets get uniform estimates, giving the bounds data.
* With the note condition expressing Weyl coherence get coherence
  of the Schur complement. Here the input signal itself sings;
  all the operators, including the high lift, preserve singing.

The low symbol comparison comes last (`emblem`). We
also record explicit formulas to return from active packets
to the stencil and its slack variables.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Rows

set_option autoImplicit false
set_option synthInstance.maxSize 256
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open ZoomCalc Ultra
open Place Symbol Stencil Minor
open scoped Matrix

open Filter

section

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  [Prices X] [PriceGroup X]

def fees (A : AddSubgroup X) : Fees A where
  pays p := {
    carrier := {x | Price p x.1}
    zero_mem' := Price.zero
    add_mem' := Price.add
    neg_mem' := Price.neg }
  mono _ _ h _ k := Price.mono k h

def makeHom (A : AddSubgroup X) (B : AddSubgroup Y)
    (f : X → Y)
    (h : ∀ x ∈ A, f x ∈ B)
    (e : ∀ x ∈ A, ∀ y ∈ A, f (x + y) = f x + f y) : A →+ B :=
  AddMonoidHom.mk' (fun x => ⟨_, h _ x.2⟩) fun x y => Subtype.ext (e _ x.2 _ y.2)

def subgroup {A : X → Prop} (h : Firm A) : AddSubgroup X where
  carrier := A
  zero_mem' := h.zero
  add_mem' := h.add
  neg_mem' := h.neg

end

variable [Boards] {d : Dim} {k : Kind}

namespace Room
variable [Zoom] (s : Room d k)

@[instance_reducible] def Signal := subgroup (s.firm_good .x)

@[instance_reducible] def Notes := subgroup (s.firm_sound Input.pad)

variable [ArcTheory] [ElemTheory]

theorem Sound.top {s : Room d k} {f} (h : s.Sound Output.pad f) :
    s.Sound Output.pad (s.top f) :=
  (chorusSolo _).top.sound _ ⟨_, h⟩

theorem top_add {f g} (hf : s.Sound Output.pad f) (hg : s.Sound Output.pad g) :
    s.top (f + g) = s.top f + s.top g :=
  (chorusSolo _).top.joint s ⟨_, hf⟩ ⟨_, hg⟩ ⟨_, hf.add hg⟩ rfl

theorem top_zero : s.top 0 = 0 := by
  have z := (s.firm_sound Output.pad).zero
  simpa using (top_add s z z).symm

def UpperGroup : AddSubgroup s.Task where
  carrier := {f | s.Sound Output.pad f ∧ s.top f = f}
  zero_mem' := ⟨(s.firm_sound _).zero, s.top_zero⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, by rw [top_add _ hf.1 hg.1, hf.2, hg.2]⟩
  neg_mem' {f} hf :=
    let h := (s.firm_sound _).neg hf.1
    ⟨h, add_left_cancel (a := s.top f) (by rw [← top_add _ hf.1 h, hf.2, add_neg_cancel, top_zero])⟩

theorem upper (f : s.UpperGroup) : s.Upper f.1 :=
  f.2.2 ▸ s.upper_top f.2.1

theorem top_mem {f} (h : s.Sound Output.pad f) : s.top f ∈ s.UpperGroup :=
  ⟨h.top, Upper.eq s (s.upper_top h)⟩

variable (t : System d k)

def row (r : Row d k) : s.Notes →+ s.Signal :=
  makeHom _ _ (fun f => s.get (s.run t f) r)
    (fun f h =>
      (((chorusSolo _).apply t false).get r).good s ⟨f, h⟩)
    (fun f h g k' =>
      (((chorusSolo _).apply t false).get r).joint_test s
        ⟨f, h⟩ ⟨g, k'⟩ ⟨_, s.Notes.add_mem h k'⟩ rfl)

def upperRow : s.Notes →+ s.UpperGroup :=
  makeHom _ _ (fun f => s.top (s.run t f))
    (fun _ h => s.top_mem (Sound.apply h t false))
    (fun f h g k' =>
      ((chorusSolo _).apply t false).top.joint s ⟨f, h⟩ ⟨g, k'⟩ ⟨_, s.Notes.add_mem h k'⟩ rfl)

def soloEnd {f} (h : Sings (solo (.x (d := d) (k := k))) .x f) :
    AddMonoid.End s.Signal :=
  AddMonoidHom.mk'
    (fun x => ⟨f s ⟨x.1, x.2⟩, h.good ..⟩)
    fun _ _ => Subtype.ext (h.joint s rfl)

def coord (j : Fin 3) : AddMonoid.End s.Signal :=
  s.soloEnd ((singsSolo .x).coord Scans.xx j)

def diff (j : Fin 3) : AddMonoid.End s.Signal :=
  s.soloEnd ((singsSolo .x).beat (Beat.x j))

def coef (r : Coeff d k) : AddMonoid.End s.Signal :=
  s.soloEnd ((singsSolo .x).solid (.eval r))

omit [ElemTheory] in
theorem coef_val (r) (f : s.Signal) (p x) :
    (s.coef r f).1 p x = s.eval p r * f.1 p x := rfl

omit [ArcTheory] [ElemTheory] in
theorem end_ext {a b : AddMonoid.End s.Signal}
    (h : ∀ f p x, (a f).1 p x = (b f).1 p x) : a = b :=
  AddMonoidHom.ext fun f => Subtype.ext (funext fun p => funext (h f p))

def coeffs : Coeff d k →+* AddMonoid.End s.Signal where
  toFun := s.coef
  map_one' := s.end_ext fun _ _ _ => by rw [coef_val, map_one, one_mul]; rfl
  map_zero' := s.end_ext fun _ _ _ => by rw [coef_val, map_zero, zero_mul]; rfl
  map_mul' _ _ := s.end_ext fun _ _ _ => by rw [coef_val, map_mul, mul_assoc]; rfl
  map_add' _ _ := s.end_ext fun _ _ _ => by rw [coef_val, map_add, add_mul]; rfl

variable [GenericTheory] [IntegrationTheory]

def model : Model (Row d k) (Col d k) (Fin 3) (Coeff d k) where
  t := s.t
  q := s.q
  t_nonneg := s.t0
  q_nonneg := s.q0.le
  Signal := s.Signal
  Cmd := s.Notes
  High := s.UpperGroup
  feeS := fees _
  feeC := fees _
  feeH := fees _
  low := s.row t
  high := s.upperRow t
  seed c f :=
    ⟨s.seed c f.1, (Chorus.seed (singsSolo _) c).sound s ⟨_, f.2⟩⟩
  mend f :=
    ⟨s.mend f.1, (chorusSolo _).mend.sound s ⟨_, f.2.1⟩⟩
  coef := s.coeffs
  x := s.coord
  diff := s.diff

theorem relations : (s.model t).Relations where
  cx r j := s.end_ext fun f p (x : X3) => mul_left_comm (s.eval p r) (x j) _
  xx i j := s.end_ext fun f p (x : X3) => mul_left_comm (x i : KC) (x j) _
  cd r i := s.end_ext fun f p x => by
    change s.eval p r * difZ (f.1 p) x (Axis.x i) =
      difZ (fun y => s.eval p r * f.1 p y) x (Axis.x i)
    rw [(HolAt.const _).difZ_mul (Good.hol f.2 _ _), difZ_const, zero_mul, zero_add]
  dd i j := s.end_ext fun f p x => (Good.hol f.2 p x).difZ_comm (Axis.x i) (Axis.x j)
  dx i j := s.end_ext fun f p (x : X3) => by
    let L := (((Scans.xx (d := d) (k := k)).read j).linear_C s p).mk' _
    have h : HolAt (fun y : X3 => (y j : KC)) x := HolAt.id.linear L
    have e : difZ (fun y : X3 => (y j : KC)) x (Axis.x i) = (Axis.x i j : KC) := by
      simpa only [difZ_id] using! HolAt.id.difZ_linear (x := x) L (Axis.x i)
    change difZ (fun y : X3 => (y j : KC) * f.1 p y) x (Axis.x i) = _
    rw [h.difZ_mul (Good.hol f.2 _ _), e, add_comm]
    split_ifs with e'
    · subst j
      rw [Axis.x, Pi.single_eq_same, KC.ofK_one, one_mul]
      rfl
    · rw [Axis.x, Pi.single_eq_of_ne (Ne.symm e'), KC.ofK_zero, zero_mul]
      rfl

end Room

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
variable (t : System d k)

/-- Error on the high rows after mending. -/
lemma breach :
    ∀ᶠ c in atTop, ∀ [Zoom] (s : Room d k) (p : ℝ) (f : s.Task),
      f ∈ s.UpperGroup → Price p f →
        Price (p + s.t - c * s.q) (s.top (s.run t (s.mend f)) - f) := by
  suffices h : ∀ o, ∀ᶠ c in atTop, ∀ [Zoom] (s : Room d k) (p : ℝ) (f : s.Task),
      f ∈ s.UpperGroup → Price p f →
        Price (p + s.t - c * s.q) ((s.top (s.run t (s.mend f)) - f) o) by
    exact (eventually_all.mpr h).mono fun _ g _ _ _ _ k pf o => g o _ _ _ k pf
  intro o
  obtain ⟨_, r, hr, e⟩ := (chorusSolo _).mend.compare_top t o
  filter_upwards [hr.cheap] with c hc
  intro _ s p f h pf b z
  have g : s.Sound Output.pad f := h.1
  have E := e s ⟨f, g⟩ b z
  dsimp only at E
  rw [s.lead_mend h.1 (s.upper ⟨_, h⟩) t, h.2] at E
  rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, E, add_sub_cancel_left]
  have hp := hc s ⟨_, h.1⟩ p pf
  exact ((s.price_tau b).ofK.mul (hp b z)).mono (by linarith)

abbrev tauVar : Coeff d k := MvPolynomial.X (.dial .tau)
abbrev zetaVar : Coeff d k := MvPolynomial.X .zeta

theorem bounds :
    ∀ᶠ c in atTop, ∀ [Zoom] (s : Room d k), (s.model t).Bounds tauVar c := by
  have x := singsSolo (Pad.x (d := d) (k := k))
  have y := (chorusSolo _).apply t false
  filter_upwards [eventually_ge_atTop 0,
    eventually_all.mpr (fun j => (x.coord Scans.xx j).cheap),
    eventually_all.mpr (fun j => (x.beat (Beat.x j)).cheap),
    eventually_all.mpr (fun j => (Chorus.seed x j).cheap),
    y.get.cheap, y.top.cheap, (chorusSolo (Output.pad (d := d) (k := k))).mend.cheap, breach t]
    with c hc g h i j k l m
  intro _ s
  constructor
  · intro p f hp b z
    change Price (p + s.t - c * s.q) (s.eval b tauVar * f.1 b z)
    rw [Room.eval_X, s.tau]
    exact ((s.price_tau b).ofK.mul (hp b z)).mono (by nlinarith [s.q0])
  · exact fun p f r => g r s ⟨f.1, f.2⟩ p
  · exact fun p f r => h r s ⟨f.1, f.2⟩ p
  · exact fun p f r => i r s ⟨f.1, f.2⟩ p
  · exact fun p f r hp => j s ⟨f.1, f.2⟩ p hp r
  · exact fun p f => k s ⟨f.1, f.2⟩ p
  · exact fun p f => l s ⟨f.1, f.2.1⟩ p
  · exact fun p f => m s p f.1 f.2

/-! ## Coherence -/

structure Hall (d : Dim) (k : Kind) where
  [zoom : Zoom]
  room : Room d k

abbrev here [Zoom] (s : Room d k) : Hall d k := ⟨s⟩

def models (h : Hall d k) : Model (Row d k) (Col d k) (Fin 3) (Coeff d k) :=
  letI := h.zoom
  h.room.model t

abbrev TuneLine (d : Dim) (k : Kind) := ∀ [Zoom] (s : Room d k), s.Signal → s.Base

def Chord (g : TuneLine d k) : Prop :=
  ∃ F, Coherent (models t) F ∧
    ∀ [Zoom] (s : Room d k) f, g s f = (F (here s) f).1

def auditorium : Bench d k where
  trial s := s.Signal
  joint _ _ _ _ := False
  fee _ _ _ := False
  note := Chord t
  nil := by
    refine ⟨_, .coef 0, fun s f => ?_⟩
    funext p x
    change 0 = s.eval p 0 * f.1 p x
    simp
  plus := by
    rintro _ _ ⟨_, h, e⟩ ⟨_, h', e'⟩
    refine ⟨_, .add h h', fun s f => ?_⟩
    simp only [e, e']
    rfl
  coef := by
    rintro _ ⟨_, h, e⟩ r
    refine ⟨_, .comp (.coef r) h, fun s f => ?_⟩
    simp only [e]
    rfl
  coord := by
    rintro _ ⟨_, h, e⟩ j
    refine ⟨_, .comp (.x j) h, fun s f => ?_⟩
    simp only [e]
    rfl

namespace Chord
variable {t} {g : TuneLine d k}

lemma good (hg : Chord t g) [Zoom] (s : Room d k) f :
    s.Good .x (g s f) := by
  obtain ⟨F, _, e⟩ := hg
  simp only [e]
  exact (F (here s) f).2

lemma eq {g' : TuneLine d k} (hg : Chord t g)
    (e : ∀ [Zoom] (s : Room d k) f p x, g s f p x = g' s f p x) :
    Chord t g' :=
  (show @g = @g' from by funext; apply e) ▸ hg

lemma sum {ι : Type} (l : Finset ι) (g : ι → TuneLine d k)
    (hg : ∀ i, Chord t (g i)) :
    Chord t (fun s f p x => ∑ i ∈ l, g i s f p x) := by
  classical
  induction l using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact (auditorium t).nil
  | @insert i l hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (auditorium t).plus (hg i) ih

lemma partialD (hg : Chord t g) (i : Fin 3) :
    Chord t (fun s f p x => difZ (g s f p) x (Axis.x i)) := by
  obtain ⟨_, h, e⟩ := hg
  simp_rw [e]
  exact ⟨_, .comp (.diff i) h, fun _ _ => rfl⟩

lemma solid (hg : Chord t g) {c} (hc : Solid (d := d) (k := k) c) :
    Chord t (fun s f p x => c s p * g s f p x) := by
  obtain ⟨r, e⟩ := hc
  simp_rw [e]
  exact (auditorium t).coef hg r

lemma dif (hg : Chord t g) {v} (hv : SolidX (d := d) (k := k) v) :
    Chord t (fun s f p x => difZ (g s f p) x (v s p)) :=
  (sum Finset.univ _ fun i => (hg.partialD i).solid (hv i)).eq
    fun s f p x => (Room.difX ((hg.good s f).hol p x) (v s p)).symm

lemma tune (hg : Chord t g) (n : ℕ) : Tune (u := auditorium t) (a := .x) n g := by
  induction n generalizing g with
  | zero => exact fun s f => (hg.good s f).hol
  | succ n ih => exact ⟨ih hg, hg, fun _ hv => ih (hg.dif hv)⟩

end Chord

theorem keynote : Sings (auditorium t) .x (fun _ f => f.1) where
  good _ f := f.2
  joint _ _ _ _ h := h.elim
  fee := ⟨0, fun _ _ _ h => h.elim⟩
  tune := Chord.tune (by
    refine ⟨_, .coef 1, fun s f => ?_⟩
    funext p x
    change _ = s.eval p 1 * f.1 p x
    rw [map_one, one_mul])

theorem chord_of_sings {g} (h : Sings (auditorium t) .x g) : Chord t g :=
  (h.tune 1).note

open MvPolynomial

abbrev Alphabet (d : Dim) (k : Kind) := MvPolynomial Letters (PlaneRing d k)

section
omit [ElemTheory] [IntegrationTheory] [GenericTheory]

abbrev Room.Reader [Zoom] (s : Room d k) :=
  Alphabet d k →+* AddMonoid.End s.Signal

structure Room.Reads [Zoom] (s : Room d k) (ρ : s.Reader) : Prop where
  coef (a) : ρ (C a) = s.coef (slotMap d k a)
  diff (j) : ρ (X (some j)) = s.diff j
  zeta : ρ (X none) = s.coef zetaVar

end

/-- Symbol-comparison obligation.
The lead seed jets agree with the matrix operator modulo a
singing correction times tau. (There is still a drift term in
reading off the joint columns.) -/
def Emblem : Prop :=
  ∀ r c, ∃ g, Sings (auditorium t) .x g ∧
    ∀ [Zoom] (s : Room d k) ρ, s.Reads ρ →
      ∀ (f : s.Signal) p x,
        s.get (s.lead t (s.seed c f.1)) r p x =
          (ρ (Symbol.matrix d k t.stress r c) f).1 p x +
          (s.z p).tau * g s f p x

def Hi (g : ∀ i, (models t i).Signal → (models t i).High) : Prop :=
  Chorus (auditorium t) Output.pad fun s f => (g (here s) f).1

set_option backward.isDefEq.respectTransparency.types false in
theorem schur (he : Emblem t) :
    Schur (models t) (Symbol.matrix d k t.stress) (slotMap d k) tauVar zetaVar (Hi t) where
  bounds :=
    let ⟨c, h⟩ := (bounds t).exists
    ⟨c, fun (@Hall.mk _ _ _ z s) => h s⟩
  relations := fun (@Hall.mk _ _ _ z s) => s.relations t
  cheap r := by
    obtain ⟨c, hc⟩ := ((singsSolo .x).solid (.eval r)).fee
    exact ⟨c, fun (@Hall.mk _ _ _ z s) p f => hc s ⟨f.1, f.2⟩ p⟩
  seed_high c := ((Chorus.seed (keynote t) c).apply t false).top
  mend_high h := Chorus.sub h (((Chorus.mend h).apply t false).top)
  mend_low {g} h r := by
    obtain ⟨_, q, hq, e⟩ := (Chorus.mend h).compare_get t r
    obtain ⟨F, hF, fe⟩ := chord_of_sings t hq
    refine ⟨F, hF, ?_⟩
    rintro ⟨s⟩ f
    have gu := s.upper (g (here s) f)
    apply Subtype.ext
    funext p x
    change s.get (s.run t (s.mend (g (here s) f).1)) r p x =
      s.eval p tauVar * (F (here s) f).1 p x
    have E := e s f p x
    dsimp only at E
    rw [s.lead_mend (g (here s) f).2.1 gu t, Room.Upper.get s gu] at E
    simp only [fe, Pi.zero_apply, zero_add] at E
    rw [Room.eval_X, s.tau]
    exact E
  seed_low c r := by
    obtain ⟨_, q, hq, e⟩ := (Chorus.seed (keynote t) c).compare_get t r
    obtain ⟨g, hg, k⟩ := he r c
    obtain ⟨F, hF, fe⟩ := chord_of_sings t (hg.add hq)
    refine ⟨F, hF, ?_⟩
    rintro ⟨s⟩ ρ h₁ h₂ h₃ f
    apply Subtype.ext
    funext p x
    change s.get (s.run t (s.seed c f.1)) r p x =
      (ρ _ f).1 p x + s.eval p tauVar * (F (here s) f).1 p x
    have E := e s f p x
    dsimp only at E
    rw [k s ρ ⟨h₁, h₂, h₃⟩] at E
    rw [← fe, Room.eval_X, s.tau]
    dsimp only
    rw [Pi.add_apply, Pi.add_apply, mul_add, ← add_assoc]
    exact E

/-! ## From approximate to exact recovery -/

namespace Room
variable [Zoom] (s : Room d k) (t : System d k)

abbrev Target := s.Packet (RowsX d k) × s.Task

def Required (f : s.Target) : Prop :=
  s.Sound (RowsX d k) f.1 ∧ f.2 ∈ s.UpperGroup

def split (f : s.Task) : s.Target := (s.get f, s.top f)

def joint (u : s.Cmd) : s.Target := s.split (s.run t u)

end Room

namespace Room
variable [Zoom] {s : Room d k}

section
omit [IntegrationTheory] [GenericTheory]

theorem Required.sub {f g} (hf : s.Required f) (hg : s.Required g) :
    s.Required (f - g) := ⟨hf.1.sub hg.1, s.UpperGroup.sub_mem hf.2 hg.2⟩

theorem Sound.split {f} (hf : s.Sound Output.pad f) :
    s.Required (s.split f) :=
  ⟨(chorusSolo _).get.sound s ⟨_, hf⟩, s.top_mem hf⟩

theorem joint_add {f g} (hf : s.Sound Input.pad f) (hg : s.Sound Input.pad g) :
    s.joint t (f + g) = s.joint t f + s.joint t g := by
  have h := (chorusSolo _).apply t false
  exact Prod.ext (h.get.joint s ⟨_, hf⟩ ⟨_, hg⟩ ⟨_, hf.add hg⟩ rfl)
    (h.top.joint s ⟨_, hf⟩ ⟨_, hg⟩ ⟨_, hf.add hg⟩ rfl)

variable (s)

lemma joint_cont (q : ℝ) :
    ∃ r, ∀ u, s.Sound Input.pad u → Price r u → Price q (s.joint t u) := by
  have h := (chorusSolo _).apply t false
  obtain ⟨c, a, b⟩ := (h.get.cheap.and h.top.cheap).exists
  use q + c * s.q
  intro u hu pu
  have pr : Price (q + c * s.q - c * s.q) (s.joint t u) :=
    ⟨a s ⟨_, hu⟩ _ pu, b s ⟨_, hu⟩ _ pu⟩
  rwa [add_sub_cancel_right] at pr

end
variable (s)

theorem exact_solution
    {loss net : ℝ} (hn : 0 < net) (h : (s.model t).Solves loss net)
    (f) (hf : s.Sound Output.pad f) (p : ℝ) (pf : Price p (s.split f)) :
    ∃ u, s.Sound Input.pad u ∧ Price (p - loss) u ∧ s.run t u = f := by
  have ap (r : ℝ) (_ : p ≤ r) (y) (hy : s.Required y) (py : Price r y) :
      ∃ u, s.Sound Input.pad u ∧ Price (r - loss) u ∧ s.Required (y - s.joint t u) ∧
        Price (r + net) (y - s.joint t u) := by
    obtain ⟨u, pu, l, g⟩ :=
      h r (fun i => ⟨_, hy.1 i⟩) ⟨_, hy.2⟩ py.1 py.2
    exact ⟨u.1, u.2, pu, hy.sub (Sound.apply u.2 t false).split, Price.sub_symm ⟨l, g⟩⟩
  obtain ⟨u, hu, pu, e⟩ :=
    correct_price (s.firm_sound _) (s.joint t) (fun _ _ => joint_add t) (joint_cont t s)
      s.Required loss hn ap (s.split f) hf.split pf
  have r := congrArg (fun v => s.put v.1 + v.2) e
  exact ⟨u, hu, pu, by simpa only [joint, split, put_top] using r⟩

/-- For slow-profile dependence we need not just a price on
the denominator but small *relative* variation along plots. -/
structure Opens (δ : Coeff d k) (r : ℝ) : Prop where
  low p : Low r (s.eval p δ)
  tiny : ∃ e > 0, ∀ ⦃p⦄, s.l.tests.plot p →
    ∀ i j, ∃ a, Price e a ∧ s.eval (p j) δ = (1 + a) * s.eval (p i) δ

variable {s}

namespace Opens

section
omit [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]

variable {δ : Coeff d k} {r : ℝ}

lemma slow (h : s.Opens δ r) {p} (hp : s.l.tests.plot p) :
    s.l.tests.code.ok fun i => (s.eval (p i) δ)⁻¹ := by
  let C := s.l.tests.code
  let f := fun i => s.eval (p i) δ
  have hf : C.ok f := (Solid.eval δ).slow s hp
  have low (i) : Low r (f i) := h.low _
  cases isEmpty_or_nonempty C.D
  · convert C.const 0 using 1
  obtain ⟨e, he, tiny⟩ := h.tiny
  let j : C.D := Classical.ofNonempty
  let x := (f j)⁻¹
  have small (i) : Price e (1 - x * f i) := by
    obtain ⟨a, ha, g⟩ := tiny hp j i
    change f i = (1 + a) * f j at g
    rw [g, mul_left_comm, inv_mul_cancel₀ (low j).ne_zero, mul_one]
    simpa using ha.neg
  let target := fun i => (f i)⁻¹
  have app (n : ℕ) : ∃ g, C.ok g ∧ Price (-r + n * e) (target - g) := by
    induction n with
    | zero =>
      simpa using show ∃ g, C.ok g ∧ Price (-r) (target - g) from
        ⟨0, C.const 0, by rw [sub_zero]; exact fun i => (low i).inv⟩
    | succ n ih =>
      obtain ⟨g, hg, pg⟩ := ih
      refine ⟨_, C.add hg (C.mul (C.const x) (C.add (C.const 1) (C.neg (C.mul hf hg)))),
        fun i => ?_⟩
      simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
      have eq : target i - (g i + x * (1 + -(f i * g i))) =
          (target - g) i * (1 - x * f i) := by
        rw [Pi.sub_apply]
        have h : target i * f i = 1 := inv_mul_cancel₀ (low i).ne_zero
        linear_combination x * h
      rw [eq, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact (pg.apply i).mul (small i)
  apply C.close
  intro q
  obtain ⟨n, hn⟩ := exists_nat_ge ((q + r) / e)
  obtain ⟨g, hg, pg⟩ := app n
  exact ⟨g, hg, pg.mono (by linarith [(div_le_iff₀ he).mp hn])⟩

end
variable {δ : Coeff d k} {r : ℝ}

theorem model (h : s.Opens δ r) : (s.model t).Opens δ r := by
  intro q f pf
  let u : s.Base := fun p x => (s.eval p δ)⁻¹ * f.1 p x
  have hs := Solid.eval δ
  have pu : Price (q - r) u := fun p x => ((h.low p).inv.mul (pf p x)).mono (by linarith)
  have gu : s.Good .x u := by
    refine ⟨(Good.toComfy f.2).mul_left ?_, _, pu⟩
    exact {
      lift := ((hs.lift s).inv fun p _ => (h.low p).ne_zero).comp LiftsOn.id.fst
        (Set.mapsTo_univ ..)
      arc := by
        intro p x hp _
        simp_rw [show ∀ i, s.eval (p i) δ = s.eval (p 0) δ from
          fun i => hs.fixed s (s.walk hp i 0)]
        exact .const _
      tie := fun e _ => congrArg Inv.inv (hs.fixed s (s.tie e))
      supp := fun _ => trivial
      slow := fun _ => h.slow
    }
  refine ⟨⟨u, gu⟩, pu, ?_⟩
  apply Subtype.ext
  funext p x
  change s.eval p δ * ((s.eval p δ)⁻¹ * _) = _
  rw [mul_inv_cancel_left₀ (h.low p).ne_zero]

end Opens

end Room

section

variable [Zoom]

/-- Active solver at a given loss. -/
structure Plays (s : Room d k) (loss : ℝ) : Prop where
  forward (f p) : s.Sound Input.pad f → Price p f → Price (p - loss) (s.run t f)
  backward (g p) : s.Sound Output.pad g → Price p g →
    ∃ f, s.Sound Input.pad f ∧ Price (p - loss) f ∧ s.run t f = g

end

/-- From a key denominator to exact recovery in any fiber with
enough precision and denominator control. -/
def Service (δ : Coeff d k) (H : ℕ) (c : ℝ) : Prop :=
  ∀ [Zoom] (s : Room d k) (r loss : ℝ),
    s.Opens δ r → 0 ≤ r → r + c * s.q ≤ loss → loss < H * s.t →
      Plays t s loss

theorem serves (δ : Coeff d k) (H : ℕ) (a : ℝ) (h : Key (models t) δ H a) :
    ∃ c : ℕ, Service t δ H c := by
  have x := chorusSolo (Output.pad (d := d) (k := k))
  obtain ⟨b, bn, x₁, x₂, y⟩ :=
    ((eventually_ge_atTop 0).and (x.get.cheap.and
      (x.top.cheap.and ((chorusSolo _).apply t false).cheap))).exists
  obtain ⟨c, hc⟩ := exists_nat_ge (max 0 a + b)
  use c
  intro _ s r loss hδ rn hl hH
  have sq := s.q0.le
  have ca : (a + b) * s.q ≤ c * s.q :=
    mul_le_mul_of_nonneg_right (by linarith [le_max_right (0 : ℝ) a]) sq
  have cb : b * s.q ≤ c * s.q :=
    mul_le_mul_of_nonneg_right (by linarith [le_max_left (0 : ℝ) a]) sq
  constructor
  · intro f p hf pf
    exact (y s ⟨_, hf⟩ p pf).mono (by linarith)
  · intro g p hg pg
    have sol : (s.model t).Solves (r + a * s.q) (H * s.t - (r + a * s.q)) :=
      h (here s) r rn (hδ.model t)
    have pf : Price (p - b * s.q) (s.split g) :=
      ⟨x₁ s ⟨_, hg⟩ p pg, x₂ s ⟨_, hg⟩ p pg⟩
    obtain ⟨f, hf, ph, e⟩ := Room.exact_solution t s
      (by linarith [mul_nonneg bn sq]) sol g hg _ pf
    exact ⟨f, hf, ph.mono (by linarith), e⟩

/-! ## Disaggregating the stencil action -/

section
omit [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]

namespace Input

abbrev Pack (d : Dim) (k : Kind) :=
  ((((d.Edge k × Word d) ⊕ d.Leg k × Fin 2 × Fin 2) ⊕ Fin 4 × Fin 4) ⊕ Fin 4) ⊕ Fin 4 × Fin 4

open Sum

def pack : Input d k ≃ Pack d k where
  toFun
    | span e o => inl (inl (inl (inl (e, o))))
    | debt i a b => inl (inl (inl (inr (i, a, b))))
    | metric a b => inl (inl (inr (a, b)))
    | cushion i => inl (inr i)
    | pass a b => inr (a, b)
  invFun
    | inl (inl (inl (inl (e, o)))) => span e o
    | inl (inl (inl (inr (i, a, b)))) => debt i a b
    | inl (inl (inr (a, b))) => metric a b
    | inl (inr i) => cushion i
    | inr (a, b) => pass a b
  left_inv i := by cases i <;> rfl
  right_inv := by rintro ((((_|_)|_)|_)|_) <;> rfl

omit [Boards] in
theorem sum {M : Type} [AddCommMonoid M] (f : Input d k → M) :
    ∑ i, f i =
      (∑ e, ∑ o, f (span e o)) +
      (∑ i, ∑ a, ∑ b, f (debt i a b)) +
      (∑ a, ∑ b, f (metric a b)) +
      (∑ i, f (cushion i)) +
       ∑ a, ∑ b, f (pass a b) := by
  rw [← pack.symm.sum_comp f]
  simp only [Pack, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

end Input

namespace Room
variable [Zoom] (s : Room d k) (t : System d k)

def slack (f : s.Cmd) : s.Task
  | .miss i a b => ∑ j : Fin 4, if cushion t.stress j i a b then
      s.spread i (f (.cushion j)) else 0
  | .stress a b => f (.pass a b) - (if t.stress then f (.pass b a) else 0)

lemma run_miss (f : s.Cmd) (i a c p) :
    s.run t f (.miss i a c) p =
      (t.rhs.lack (s.z p)
        (fun e o => f (.span e o) p) (fun b => f (.debt i a b) p) i a c +
       s.slack t f (.miss i a c) p) := by
  funext z
  rw [run, apply, Input.sum]
  simp only [kernel, slack, Tail.lack, Bool.false_eq_true, ↓reduceIte, Pi.add_apply,
    Finset.sum_apply, Pi.zero_apply, Finset.sum_const_zero, add_zero]
  apply congrArg (· + _)
  apply congrArg (_ + ·)
  rw [Finset.sum_eq_single i, Finset.sum_eq_single a]
  · simp
  · intro j _ h; simp [h]
  · simp
  · intro j _ h; simp [h]
  · simp

lemma run_stress (f : s.Cmd) (μ ν p) :
    s.run t f (.stress μ ν) p =
      ((if t.stress then t.rhs.stress (s.z p)
        (fun e o => f (.span e o) p) (fun i a b => f (.debt i a b) p)
        (fun a b => f (.metric a b) p) μ ν else 0) +
       s.slack t f (.stress μ ν) p) := by
  funext x
  rw [run, apply, Input.sum]
  cases h : t.stress <;>
    simp [h, kernel, slack, Tail.stress, Finset.sum_apply, Staff.pass, Matrix.single,
      sub_mul, Finset.sum_sub_distrib, ite_and, Finset.sum_ite_irrel]

lemma slack_add (f g) : s.slack t (f + g) = s.slack t f + s.slack t g := by
  funext o
  cases o with
  | miss i a b =>
    simp only [slack, Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split
    · funext p z
      exact mul_add _ _ _
    · simp
  | stress μ ν =>
    simp only [slack, Pi.add_apply]
    split <;> abel

lemma slack_where (f : s.Cmd) (i a b)
    (h : s.slack t f (.miss i a b) ≠ 0) :
    t.stress ∧ (∃ j, i = pin d k j) ∧ a = 0 ∧ b = 0 := by
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split at hj
  · rename_i e
    simp only [cushion, decide_eq_true_eq] at e
    exact ⟨e.1, ⟨j, e.2.1⟩, e.2.2⟩
  · contradiction

lemma slack_off (ht : t.stress = false) (f : s.Cmd) (i a b) :
    s.slack t f (.miss i a b) = 0 := by
  simp [slack, cushion, ht]

end Room
end

omit [IntegrationTheory] [GenericTheory]

namespace Room
variable [Zoom] (s : Room d k) (t : System d k)

omit [ArcTheory] in
lemma slack_price (q) (f : s.Cmd) (h : Price q f) :
    Price q (s.slack t f) := by
  rintro (⟨i, a, b⟩ | ⟨μ, ν⟩)
  · rw [slack]
    apply Price.sum
    intro j _
    split
    · intro p z
      exact (((s.covers _).price _).mul (h.apply (.cushion j) |>.apply p |>.apply _)).mono
        (le_of_eq (zero_add q).symm)
    · exact .zero
  · rw [slack]
    refine (h.apply _).sub ?_
    split
    · exact h _
    · exact .zero

lemma slack_diag (q) (f : s.Cmd) (i a b p) (z : X3 × Y2)
    (h : Price q (s.slack t f (.miss i a b) p (s.spine i p z.1))) :
    Price q (s.slack t f (.miss i a b) p z) := by
  have pr := ((s.covers (.m i)).price (z - s.spine i p z.1)).mul h
  rw [zero_add] at pr
  convert pr using 1
  simp only [slack, Finset.sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  split
  · rw [spread_at]
    rfl
  · simp

lemma slack_sound (f : s.Cmd) (h : s.Sound Input.pad f) :
    s.Sound Output.pad (s.slack t f) := by
  rintro (⟨i, a, b⟩ | ⟨μ, ν⟩)
  · rw [slack]
    apply (subgroup (s.firm_good _)).sum_mem
    intro j _
    split
    · exact Good.fork (h (.cushion j)) none
    · exact (s.firm_good _).zero
  · rw [slack]
    refine (s.firm_good _).sub (h (.pass μ ν)) ?_
    split
    · exact h (.pass ν μ)
    · exact .zero

end Room

end

/-!
# Reading the glyph

F.D5b: the first normal jets at the leading stencil give just the
plane symbol, with the readback slope modified by drift. The
modification too is coherent in families.
-/

noncomputable section
open ZoomCalc Ultra
open Place Symbol Stencil Minor
open scoped Matrix

variable [Boards] {d : Dim} {k : Kind}

/-! ## Actual readback jets -/

namespace Room

variable [Zoom] (s : Room d k) (p : s.P)
  (e : d.Edge k) (g : Duo d) (j : d.Part)

/-- Base displacement and offset from freeing the given normal.
Versions of `step` and `defect` with the drift. -/
def stride (n : Fin 2) : X3 :=
  s.readback p e g (s.slit p e j (Axis.my n))

def flaw (n : Fin 2) (l : d.Part) (m : Fin 2) : K :=
  s.offset p e l g m (s.slit p e j (Axis.my n))

abbrev Mark (d : Dim) := Option (d.Part × Fin 2)

def echo (f : s.Base) (x : X3) (t : Mark d) : Jet → KC
  | none => if t.isSome then 0 else f p x
  | some n =>
    match t with
    | none => ∑ i, s.stride p e g j n i * difZ (f p) x (Axis.x i)
    | some (l, m) => s.flaw p e g j n l m * f p x

variable [ArcTheory] [ElemTheory]

lemma flag_good {f} (h : s.Good .x f) (t) :
    s.Good (.w e) (s.flag e g t f) :=
  ((singsSolo _).flag e g t).good s ⟨_, h⟩

lemma sail_at (f : s.Base) (x : X3) :
    s.sail e g f p ((s.z p).hit e x) = f p x := by
  simpa only [readback_hit] using eq_of_eventuallyEq_nhdsZ (s.sail_near e g f p x)

lemma flag_at (f : s.Base) (x : X3) (t) :
    s.flag e g t f p ((s.z p).hit e x) = s.echo p e g j f x t none := by
  rcases t with _|⟨l, m⟩ <;> simp [flag, sail_at, echo]

lemma dif_sail {f} (h : s.Good .x f) (x v) :
    difZ (s.sail e g f p) ((s.z p).hit e x) v =
      difZ (f p) x (s.readback p e g v) := by
  rw [difZ_congr (s.sail_near e g f p x)]
  let y := (s.z p).hit e x
  let L := ((Scans.readback e g).toX.linear s p).mk' _
  have k : HolAt (s.readback p e g) y := HolAt.id.linear L
  have d : difZ (s.readback p e g) y v = s.readback p e g v := by
    simpa only [difZ_id] using! HolAt.id.difZ_linear (x := y) L v
  rw [(h.hol p _).difZ_comp k, d, readback_hit]

lemma dif_flag {f} (h : s.Good .x f) (x t n) :
    difZ (s.flag e g t f p) ((s.z p).hit e x) (s.slit p e j (Axis.my n)) =
      s.echo p e g j f x t (some n) := by
  rcases t with _|⟨l, m⟩
  · rw [flag, dif_sail _ _ _ _ h, difX (h.hol _ _)]
    rfl
  · let y := (s.z p).hit e x
    let v := s.slit p e j (Axis.my n)
    let L := ((reading_offset e l g m).linear_C s p).mk' _
    have k : HolAt (fun z => (s.offset p e l g m z : KC)) y := HolAt.id.linear L
    have a : HolAt (s.sail e g f p) y := (s.flag_good e g h none).hol ..
    have d : difZ (fun z => (s.offset p e l g m z : KC)) y v = s.flaw p e g j n l m := by
      simpa only [difZ_id] using! HolAt.id.difZ_linear (x := y) L v
    rw [flag, k.difZ_mul a, d, sail_at, offset_zero, KC.ofK_zero, zero_mul, add_zero]
    rfl

lemma pick_transact {f} (h : s.Good .x f) (x t w i a b n) :
    s.pick i n (s.transact e w (s.flag e g t f) i a b) p x =
    if d.On e i ∧ w (d.part i) = a then
      ((s.z p).s.edge e).action (Function.update w (d.part i) b) *
        s.echo p e g (d.part i) f x t n
    else 0 := by
  unfold transact
  split_ifs with good
  · let j := d.part i
    let y := s.spine i p x
    have carrier := Carrier.slit e j good.1
    let L := (carrier.linear s p).mk' _
    have diag : s.slit p e j y = (s.z p).hit e x := carrier.diag s p x
    cases n with
    | none => simp only [pick]; rw [diag, s.flag_at p e g j]
    | some n =>
      have k : HolAt (s.slit p e j) y := HolAt.id.linear L
      have a := (s.flag_good e g h t).hol p (s.slit p e j y)
      have d : difZ (s.slit p e j) y (Axis.my n) = s.slit p e j (Axis.my n) := by
        simpa only [difZ_id] using! HolAt.id.difZ_linear (x := y) L (Axis.my n)
      simp only [pick]
      rw [(HolAt.const _).difZ_mul (a.comp k), difZ_const,
        zero_mul, zero_add, a.difZ_comp k, d, diag, s.dif_flag _ _ _ _ h]
  · cases n <;> simp [pick]

end Room

namespace Room
variable [Zoom] (s : Room d k) (t : System d k) (f : s.Base)

/-- Leading low seed outputs. -/
def tune (p : s.P) (x : X3) : Row d k → Col d k → KC
  | .miss i a b n, .miss j u v m =>
    if i = j ∧ a = u ∧ b = v ∧ n = m then s.flux i f p x else 0
  | .miss i a b n, .joint e w g t =>
    if d.On e i ∧ w (d.part i) = a then
      ((s.z p).s.edge e).action (Function.update w (d.part i) b) *
        s.echo p e g (d.part i) f x t n
    else 0
  | .miss i a b n, .cushion j =>
    if cushion t.stress j i a b ∧ n = none then f p x else 0
  | .stress μ ν, .miss i a b n =>
    if t.stress ∧ a = b ∧ n = none then (s.z p).pressure i μ ν * f p x else 0
  | .stress μ ν, .metric u v =>
    if t.stress then s.curve u v f μ ν p x else 0
  | .stress μ ν, .pass u v => Staff.pass t.stress u v μ ν * f p x
  | _, _ => 0

variable [ArcTheory] [ElemTheory] {f}

lemma pick_fork_eq (h : s.Good .x f) (i n m) :
    s.pick i n (s.fork i m f) = if n = m then f else 0 := by
  funext p x
  rw [pick_fork _ h]
  split <;> rfl

lemma tune_eq (h : s.Good .x f) (r c p x) :
    s.get (s.lead t (s.seed c f)) r p x = s.tune t f p x r c := by
  cases r <;> cases c <;>
    simp only [get, seed, lead, apply_single, kernel, ↓reduceIte, tune, pick_zero, Pi.zero_apply]
  case miss.miss i a b n j u v m =>
    simp only [eq_comm (a := i), eq_comm (a := a), eq_comm (a := b),
      ← @and_assoc (j = i) (u = a) _, ite_and (j = i ∧ u = a), ite_and (v = b)]
    split
    · rename_i e
      rcases e with ⟨rfl, _⟩
      split_ifs with hv hn
      · rw [pick_glide _ _ (h.fork m), pick_fork_eq _ h, ite_eq_left hn]
      · rw [pick_glide _ _ (h.fork m), pick_fork_eq _ h, ite_eq_right hn,
          flux_eq _ _ _ _ _ (.const 0)]
        have : difZ ((0 : s.Base) p) x (s.vector j p) = 0 := difZ_const ..
        rw [this]
        simp
      · exact congrFun (congrFun (s.pick_zero _ _) p) x
    · rw [pick_zero]; rfl
  case miss.joint => rw [pick_transact _ _ _ _ h]
  case miss.cushion =>
    rw [ite_and]
    split
    · exact pick_fork _ h _ none p x
    · rw [pick_zero]; rfl
  case stress.miss μ ν i a b n =>
    simp only [pressurize, pick_fork _ h, eq_comm (a := none) (b := n), ite_and]
    split_ifs <;> simp
  case stress.joint => simp
  case stress.metric => split <;> rfl

end Room

/-! ## Cost of using drift -/

namespace Room
variable [Zoom] (s : Room d k) (p : s.P)
  (e : d.Edge k) (g : Duo d) (j : d.Part)

def detour (n : Fin 2) (l : d.Part) : K :=
  (s.z p).tau ^ 2 * (s.z p).s.cost (d.hit e l) * s.stride p e g j n 2

def offStep (n : Fin 2) (i : Fin 3) : K :=
  if i = 0 then -s.detour p e g j n g.1.1 else 0

def offDefect (n : Fin 2) (l : d.Part) (m : Fin 2) : K :=
  if m = 1 then s.detour p e g j n g.1.1 - s.detour p e g j n l else 0

def offEcho (f : s.Base) (x : X3) (t : Mark d) : Jet → KC
  | none => 0
  | some n =>
    match t with
    | none => ∑ i, s.offStep p e g j n i * difZ (f p) x (Axis.x i)
    | some (l, m) => s.offDefect p e g j n l m * f p x

def off (f : s.Base) (x : X3) : Row d k → Col d k → KC
  | .miss i a b n, .joint e w g t =>
    if d.On e i ∧ w (d.part i) = a then
      ((s.z p).s.edge e).action (Function.update w (d.part i) b) *
        s.offEcho p e g (d.part i) f x t n
    else 0
  | _, _ => 0

end Room

section
variable (e : d.Edge k) (g : Duo d) (j : d.Part) (n : Fin 2)

namespace SolidK

lemma detour (l) : SolidK fun s p => s.detour p e g j n l :=
  let car := (Scans.readback e g).toX.comp (Carrier.slit e j rfl)
  ((tau.pow 2).mul (cost (d.hit e l))).mul (car.solid _ (Beat.my _ n).solid 2)

lemma offStep (i) : SolidK fun s p => s.offStep p e g j n i := by
  unfold Room.offStep
  split_ifs
  · exact (detour ..).neg
  · exact zero

lemma offDefect (l m) : SolidK fun s p => s.offDefect p e g j n l m := by
  unfold Room.offDefect
  split_ifs
  · exact (detour ..).sub (detour ..)
  · exact zero

end SolidK

variable [ArcTheory] {u : Bench d k} {f : Booklet u .x}

lemma Sings.offEcho (h : Sings u .x f) (t n) :
    Sings u .x fun s i p x => s.offEcho p e g j (f s i) x t n := by
  cases n
  · exact .zero
  rcases t with _ |⟨l, m⟩
  · simp only [Room.offEcho]
    exact .sum _ _ fun i _ => (h.beat (Beat.x i)).solid (SolidK.offStep ..)
  · exact h.solid (SolidK.offDefect ..)

lemma Sings.off (h : Sings u .x f) (r c) :
    Sings u .x fun s i p x => s.off p (f s i) x r c := by
  cases r <;> cases c <;> simp only [Room.off] <;> try exact .zero
  split_ifs
  · exact (h.offEcho ..).solid (SolidK.action ..)
  · exact .zero

end

/-! ## Resonance with the plane matrix -/

namespace Room

open MvPolynomial

variable [Zoom] (s : Room d k) (p : s.P)

def listen : PlaneRing d k →+* KC :=
  (s.eval p).comp (slotMap d k)

/-- Matching constants between the symbolic matrix computation
and the profile computation. -/
def Like (P : Alphabet d k) (c : KC) : Prop :=
  ∃ a, C a = P ∧ s.listen p a = c

namespace Like
variable {s p} {A B : Alphabet d k} {u v : KC}

lemma mul (h : s.Like p A u) (g : s.Like p B v) : s.Like p (A * B) (u * v) := by
  obtain ⟨a, rfl, rfl⟩ := h
  obtain ⟨b, rfl, rfl⟩ := g
  exact ⟨a * b, map_mul .., map_mul ..⟩

variable (s p)

lemma factor (a b μ ν i j) :
    s.Like p (Rows.factor a b μ ν i j) (Rows.factor a b μ ν i j) :=
  ⟨_, map_factor .., map_factor ..⟩

lemma pass (stress a b μ ν) :
    s.Like p (Staff.pass stress a b μ ν) (Staff.pass stress a b μ ν) :=
  ⟨_, Rows.map_pass .., Rows.map_pass ..⟩

end Like

abbrev key (d : Dim) (k : Kind) : Staff d k (Alphabet d k) :=
  (staff d k).map C

lemma likeI : s.Like p (key d k).I KC.I := by
  refine ⟨_, rfl, ?_⟩
  change s.eval p (rename _ (C _)) = _
  rw [rename_C, eval_C, complex_I]

variable [ArcTheory]

/-- One test and observation point for the reader action. -/
structure Ear (s : Room d k) where
  ρ : s.Reader
  ok : s.Reads ρ
  p : s.P
  x : X3
  f : s.Signal

namespace Ear

variable {s} (u : s.Ear)

def μ : Alphabet d k →+ KC where
  toFun A := (u.ρ A u.f).1 u.p u.x
  map_add' A B := by rw [map_add]; rfl
  map_zero' := by rw [map_zero]; rfl

lemma one : u.μ 1 = u.f.1 u.p u.x := by
  change (u.ρ 1 u.f).1 u.p u.x = _
  rw [map_one]
  rfl

lemma mul {A c} (h : s.Like u.p A c) (B) : u.μ (A * B) = c * u.μ B := by
  obtain ⟨a, rfl, rfl⟩ := h
  change (u.ρ _ u.f).1 u.p u.x = _
  rw [map_mul, u.ok.coef]
  rfl

lemma scalar {A c} (h : s.Like u.p A c) : u.μ A = c * u.f.1 u.p u.x := by
  simpa only [mul_one, one] using u.mul h 1

lemma axial (A) : u.μ (X none * A) = (s.z u.p).zeta * u.μ A := by
  change (u.ρ _ u.f).1 u.p u.x = _
  rw [map_mul, u.ok.zeta]
  change s.eval u.p zetaVar * u.μ A = _
  rw [eval_X, s.zeta]

lemma diff (j) : u.μ (X (some j)) = difZ (u.f.1 u.p) u.x (Axis.x j) := by
  change (u.ρ _ u.f).1 u.p u.x = _
  rw [u.ok.diff]
  rfl

abbrev cov (d : Dim) (k : Kind) := (key d k).covector X

lemma zero_axis (A) :
    u.μ (cov d k 0 * A) = KC.I * (s.z u.p).zeta * u.μ A := by
  rw [cov, Staff.covector, Fin.cons_zero, mul_assoc, u.mul (s.likeI u.p), axial, mul_assoc]

lemma first (j) : u.μ (cov d k j) =
    grad (s.z u.p).zeta (partsD (u.f.1 u.p) u.x) j := by
  cases j using Fin.cases with
  | zero =>
    rw [← mul_one (cov _ _ 0), zero_axis, one]
    rfl
  | succ j =>
    rw [cov, Staff.covector, Fin.cons_succ, diff, grad, Fin.cons_succ]
    rfl

lemma second (i j) : u.μ (cov d k i * cov d k j) =
    hess (s.z u.p).zeta (partsD (u.f.1 u.p) u.x) i j := by
  cases i using Fin.cases with
  | zero =>
    rw [zero_axis, first]
    rfl
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      rw [mul_comm, zero_axis, first, hess, grad, Fin.cons_succ, grad, Fin.cons_succ]
      rfl
    | succ j =>
      rw [cov, Staff.covector, Fin.cons_succ, Fin.cons_succ]
      change (u.ρ _ u.f).1 u.p u.x = _
      rw [map_mul, u.ok.diff, u.ok.diff, hess, grad, Fin.cons_succ, grad, Fin.cons_succ]
      rfl

lemma metric (a b i j) :
    u.μ (-EE.symbol Symbol.eta Symbol.eta (cov d k) (Staff.unit a b) i j) =
      s.curve a b u.f.1 i j u.p u.x := by
  rw [factor_symbol, curve, leadH, factor_sum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  rw [u.mul (Like.factor ..), second]

end Ear

section
omit [ArcTheory]

local instance : Algebra ℂ KC := KC.complex.toAlgebra

omit [Boards] in
lemma of_real (x : ℝ) :
    algebraMap ℂ KC (algebraMap ℝ ℂ x) = algebraMap K KC (algebraMap ℝ K x) := by
  change KC.complex ↑x = _
  simp
  rfl

lemma listen_eq : s.listen p =
    (aeval (algebraMap K KC ∘ (board d k).values (s.z p).s)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change s.eval p (rename _ (C c)) = aeval _ (C c)
    rw [rename_C, eval_C, aeval_C]; rfl
  · intro i
    change s.eval p (rename _ (X i)) = aeval _ (X i)
    rw [rename_X, eval_X, s.slot, aeval_X]; rfl

def timber {R : Type} [Field R] [CharZero R] (a : Sample (d.Leg k) R) :
    Staff d k R where
  s := a
  action e := (a.edge e).action
  sep e g := (gap a (.sep e g))⁻¹
  I := 0

omit [Zoom] [Boards] in
lemma observe_timber {R S : Type} [Field R] [CharZero R] [CommRing S] [Algebra ℂ S]
    (a : Sample (d.Leg k) R) (f : R →+* S) :
    observe a f = {(timber a).map f with I := algebraMap ℂ S Complex.I} := rfl

abbrev wood := timber (s.z p).s

lemma copies' :
    Copies (s.listen p) (staff d k)
      (observe (s.z p).s (algebraMap K KC)) := by
  rw [listen_eq]
  exact observe_copies _ _ (Boards.fires _ (s.fuel p).regular) of_real

lemma copies :
    Copies (s.listen p) (staff d k)
      {(s.wood p).map (algebraMap K KC) with I := algebraMap ℂ KC Complex.I} := by
  simpa only [observe_timber] using s.copies' p

lemma like_w (i) :
    s.Like p ((key d k).s.w i) ((s.z p).s.w i) :=
  ⟨_, ((staff d k).copies C).maps.w _, (s.copies p).maps.w _⟩

lemma like_k (i j) :
    s.Like p ((key d k).s.k i j) ((s.z p).s.k i j) :=
  ⟨_, ((staff d k).copies C).maps.k _ _, ((s.copies p).maps.k _ _).trans
    (((s.wood p).copies (algebraMap K KC)).maps.k i j).symm⟩

lemma like_action (e w) :
    s.Like p ((key d k).action e w) (((s.z p).s.edge e).action w) :=
  ⟨_, rfl, (s.copies' p).action e w⟩

omit [Zoom] [Boards] in
lemma step_hidden {R : Type} [CommRing R] (h : Staff d k R) (a) :
    ({h with I := a} : Staff d k R).step = h.step := rfl

omit [Zoom] [Boards] in
lemma defect_hidden {R : Type} [CommRing R] (h : Staff d k R) (a) :
    ({h with I := a} : Staff d k R).defect = h.defect := rfl

lemma like_step (e g j n i) :
    s.Like p ((key d k).step e g j n i) ((s.wood p).step e g j n i) := by
  refine ⟨_, ((staff d k).copies C).step e g j n i, ?_⟩
  rw [(s.copies p).step, step_hidden]
  exact (((s.wood p).copies (algebraMap K KC)).step e g j n i).symm

lemma like_defect (e g j n l m) :
    s.Like p ((key d k).defect e g j n l m) ((s.wood p).defect e g j n l m) := by
  refine ⟨_, ((staff d k).copies C).defect e g j n l m, ?_⟩
  rw [(s.copies p).defect, defect_hidden]
  exact (((s.wood p).copies (algebraMap K KC)).defect e g j n l m).symm

end

section
omit [ArcTheory]

variable (e : d.Edge k) (g : Duo d) (j : d.Part) (n : Fin 2)

lemma slit_normal :
    s.slit p e j (Axis.my n) = Staff.pulse j n := by
  funext l m
  by_cases h : j = l
  · subst l
    simp [Axis.my, Axis.y, Pi.single_apply, Staff.pulse, eq_comm]
  · simp [s.slit_ne _ _ (Ne.symm h), Axis.my, Staff.pulse, h]

lemma stride_eq (i) :
    s.stride p e g j n i =
      (s.wood p).step e g j n i + (s.z p).tau * s.offStep p e g j n i := by
  unfold offStep detour stride
  rw [slit_normal]
  let a := d.hit e g.1.1
  let x := (s.z p).s.x a
  let z := (s.z p).s.z a
  let c := (s.z p).s.cost a
  let t := (s.z p).tau
  let b := fun z => back x z (s.sepInv p e g) (Staff.pulse j n g.1.1) (Staff.pulse j n g.1.2)
  let w := z - t ^ 3 * c
  change b w i = b z i + t * (if i = 0 then -(t ^ 2 * c * b w 2) else 0)
  fin_cases i <;> simp [b, w, back]
  ring

lemma flaw_eq (l m) :
    s.flaw p e g j n l m =
      (s.wood p).defect e g j n l m + (s.z p).tau * s.offDefect p e g j n l m := by
  let a := d.hit e l
  let x := (s.z p).s.x a
  let z := (s.z p).s.z a
  let c := (s.z p).s.cost a
  let t := (s.z p).tau
  let v := s.stride p e g j n
  let u := (s.wood p).step e g j n
  let b := s.detour p e g j n g.1.1
  have h i : v i = u i + t * (if i = 0 then -b else 0) := s.stride_eq ..
  change s.slit p e j (Axis.my n) l m - intercept x (z - t ^ 3 * c) v m =
    Staff.pulse j n l m - intercept x z u m +
      t * (if m = 1 then b - t ^ 2 * c * v 2 else 0)
  rw [slit_normal]
  fin_cases m <;> simp [intercept, h]
  ring

end

namespace Ear
variable {s} (u : s.Ear)

lemma echo (e g j l n) :
    s.echo u.p e g j u.f.1 u.x l n =
    u.μ ((key d k).read e g l X j n) +
      (s.z u.p).tau * s.offEcho u.p e g j u.f.1 u.x l n := by
  cases n with
  | none => cases l <;> simp [Room.echo, Staff.read_base, offEcho, one]
  | some n =>
    rcases l with _ | ⟨i, m⟩
    · rw [Room.echo, Staff.read_free, offEcho, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [s.stride_eq _ _ _ _ _ i, u.mul (s.like_step ..), diff, KC.ofK_add, KC.ofK_mul]
      ring
    · rw [Room.echo, Staff.read_defect, offEcho, s.flaw_eq, u.scalar (s.like_defect ..),
        KC.ofK_add, KC.ofK_mul]
      ring

lemma flow (i) :
    u.μ (4 * (key d k).I * (key d k).s.w i * (cov d k ⬝ᵥ (key d k).s.k i)) =
      s.flux i u.f.1 u.p u.x := by
  have a : s.Like u.p 4 4 := ⟨4, map_ofNat .., map_ofNat ..⟩
  rw [flux, Stamp.transport, u.mul ((a.mul (s.likeI _)).mul (s.like_w ..))]
  unfold dotProduct
  rw [map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, u.mul (s.like_k ..), first, mul_comm]

lemma pressure (i a b) :
    u.μ (-2 * ((key d k).s.w i) ^ 2 * (key d k).s.k i a * (key d k).s.k i b) =
    (s.z u.p).pressure i a b * u.f.1 u.p u.x := by
  have h2 : s.Like u.p (-2) (-2) := ⟨-2, by simp [map_ofNat], by simp [map_ofNat]⟩
  have w := s.like_w u.p i
  rw [sq, u.scalar (((h2.mul (w.mul w)).mul (s.like_k ..)).mul (s.like_k ..))]
  simp [Stamp.pressure, sq]

theorem agrees (t : System d k) (r c) :
    s.tune t u.f.1 u.p u.x r c =
      u.μ ((key d k).entry t.stress X r c) +
        (s.z u.p).tau * s.off u.p u.f.1 u.x r c := by
  cases r <;> cases c <;> simp only [tune, off, Staff.entry, map_zero, mul_zero, add_zero]
  case miss.miss =>
    split
    · exact (u.flow _).symm
    · exact (map_zero _).symm
  case miss.joint =>
    simp only [Staff.flatten, ite_and]
    split_ifs
    · rw [u.echo, u.mul (s.like_action ..)]
      rw [mul_add, mul_left_comm _ ((s.z u.p).tau : KC)]
    · simp
    · simp
  case miss.cushion =>
    simp only [cushion, decide_eq_true_eq, and_assoc]
    split
    · exact u.one.symm
    · exact (map_zero _).symm
  case stress.miss =>
    split
    · exact (u.pressure ..).symm
    · exact (map_zero _).symm
  case stress.metric =>
    split
    · exact (u.metric ..).symm
    · exact (map_zero _).symm
  case stress.pass =>
    exact (u.scalar (Like.pass ..)).symm

end Ear

end Room

theorem emblem [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] (t : System d k) :
    Emblem t := by
  intro r c
  refine ⟨_, (keynote t).off r c, ?_⟩
  intro _ s ρ h f p x
  rw [s.tune_eq t f.2]
  exact Room.Ear.agrees (s := s) ⟨ρ, h, p, x, f⟩ t r c

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Rows
