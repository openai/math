module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Product
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Slices

/-! # Settings, compressed constants

Compress an operation into short intervals in some auxiliary variable t:
shift down, apply, project back to initial interval, shift up.
The prototype constant C(b) is compression of unary paint at b.


-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Jump
open SharedCat Common.Hodge Marker


open FM
attribute [-simp] End.one_def End.mul_def

variable {p : Nat.Primes}

namespace Console

variable {K : Type*} [Zero K] [One K] [Inv K] {u : Pitch}
    {C : Type*} [Category* C] [Abelian C] {X : C}
    (k : Console K (End X) u)

def squeeze (d) (a : End X) := k.rack d (k.low d * a)

lemma squeeze_sub (d a b) :
    k.squeeze d (a-b) = k.squeeze d a - k.squeeze d b := by
  simp [squeeze,mul_sub,rack_sub]

lemma Matches.squeeze {k : Console K (End X) u} {Y : C} {l : Console K (End Y) u}
    {f : X ⟶ Y} (h : k.Matches l f) (d)
    {a b} (he : Links f a b) :
    Links f (k.squeeze d a) (l.squeeze d b) :=
  h.rack d ((h.low d).mul he)

variable {k} {S T : Subobject X} {a b : End X}

lemma Central.squeeze_eq (h : k.Central a) {d} (hd : 0 < d) : k.squeeze d a = a :=
  act_ext fun _ => rack_value Stable.top hd h
    (fun _ _ hx => by rw [mul_act,k.mem_deg.mp (h.deg hx)]) (mem_top _)

lemma central_int (k : Console K (End X) u) (n : ℤ) : k.Central n :=
  fun _ _ => Commute.intCast_left ..


lemma squeeze_sends (hs : k.Stable S) (ht : k.Stable T) {d}
    (h : ∀ ⦃x⦄, x ∈ S → x ∈ k.deg d → a ❯ x ∈ T) :
    Sends (k.squeeze d a) S T :=
  rack_sends hs ht (fun _ hx hd => by rw [mul_act]; exact ht.low _ (h hx hd))

lemma squeeze_int (hs : k.Stable S) (ht : k.Stable T) {d} (hd : 0 < d) (n : ℤ)
    (h : ∀ ⦃x⦄, x ∈ S → x ∈ k.deg d → k.low d ❯ (a ❯ x - n • x) ∈ T)
    {x} (hx : x ∈ S) :
    k.squeeze d a ❯ x - n • x ∈ T := by
  rw [← intCast_act,← (k.central_int n).squeeze_eq hd,← sub_act,← squeeze_sub]
  exact rack_sends hs ht (fun _ ha hb => by rw [mul_act,sub_act,intCast_act]; exact h ha hb) hx

end Console

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]

def palette (s : ℝ) (b : TiltInt p) : Stencil p (Fp p) where
  c i := bud (b - digit i)
  depth := s
  label := ink

lemma palette_width (s) (b : TiltInt p) :
    (palette s b).width = p * s := by
  simp [Stencil.width,palette,Fp,ZMod.card]

lemma palette_ready {s} {t : Track} (hs : 0 ≤ s) (ha : (p:ℝ)*s ≤ t.A) (b : TiltInt p) :
    (palette s b).Ready t where
  apart := fun _ _ h => bud_apart (by simpa only [map_sub,Ne,sub_right_inj] using! digit_inj.ne h)
  nonneg := hs
  bound := by rwa [palette_width]

abbrev Window.paint (W : Window p C) (t : Track) (s : ℝ) (b : TiltInt p) :=
  (palette s b).interp W t

/-- Good powers for reading depth s and allowable degree gain R. -/
def Window.Gain (p : Nat.Primes) (s R d a : ℝ) :=
  0 ≤ a ∧ ∃ k : ℕ, s ≤ (p : ℝ)^k * (d - 5*a) ∧ (p : ℝ)^k * d ≤ R

def seedOri : Ori := default

/-- Parameters for interpolation. -/
structure Dial (p : Nat.Primes) where
  /-- Auxiliary variable -/
  t : Ori
  /-- Reading depth -/
  s : ℝ
  /-- Efficiency cap -/
  R : ℝ
  /-- Compression bin width -/
  δ : ℝ
  lower : s ≤ R
  upper : R ≤ 1.01 * s
  positive : 0 < δ
  small : δ ≤ s / 100
  wide : 4 * (p * s) ≤ t.aperture

namespace Dial

variable (D : Dial p)

def gain := D.s - D.δ
def cost := D.R + D.δ
def breadth := (p:ℝ) * D.s
def width := D.breadth + D.δ

lemma pos : 0 < D.s := by linarith [D.positive,D.small]
lemma δ_le : D.δ ≤ D.s := by linarith [D.small,D.pos]


lemma gain_lb : 0.99 * D.s ≤ D.gain := by unfold gain; linarith [D.small]
lemma gain_pos : 0 < D.gain := by linarith [D.gain_lb,D.pos]
lemma cost_lb : D.s ≤ D.cost := by unfold cost; linarith [D.lower,D.positive]
lemma cost_pos : 0 < D.cost := D.pos.trans_le D.cost_lb
lemma cost_ub : D.cost ≤ 1.02 * D.s := by unfold cost; linarith [D.small,D.upper]
lemma breadth_lb : 2 * D.s ≤ D.breadth :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast p.prop.two_le) D.pos.le
lemma affordable : D.cost ≤ D.breadth := by linarith [D.cost_ub,D.breadth_lb,D.pos]
lemma breadth_pos : 0 < D.breadth := D.cost_pos.trans_le D.affordable
lemma wide' : 4 * D.breadth ≤ D.t.aperture := D.wide
lemma breadth_ok : D.breadth ≤ D.t.aperture := by linarith [D.breadth_pos,D.wide']
lemma cost_le : D.cost ≤ D.width := D.affordable.trans (le_add_of_nonneg_right D.positive.le)
lemma width_pos : 0 < D.width := D.cost_pos.trans_le D.cost_le

/-- Specialization depth -/
def echo (D : Dial p) := D.s / 5
lemma echo_pos (D : Dial p) : 0 < D.echo := by unfold echo; linarith [D.pos]
lemma echo_le (D : Dial p) : D.echo ≤ D.s := by unfold echo; linarith [D.pos]

def tint := D.s - D.echo
def color := (p:ℝ) * D.tint

lemma tint_lb : D.δ ≤ D.tint := by unfold tint echo; linarith [D.small,D.pos]
lemma tint_pos : 0 < D.tint := D.positive.trans_le D.tint_lb

lemma color_lb : D.cost ≤ D.color := by
  have h : 2 * D.tint ≤ D.color :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast p.prop.two_le) D.tint_pos.le
  unfold tint echo at h
  linarith [D.cost_ub,D.pos]

lemma color_ok : D.color ≤ D.t.aperture :=
  (mul_le_mul_of_nonneg_left (sub_le_self _ D.echo_pos.le) (Nat.cast_nonneg _)).trans D.breadth_ok

variable (W : Window p C)

abbrev panel := W.pad (aux D.t)
abbrev paint := W.paint (aux D.t) D.tint

/-- Compressed unary interpolant, giving a candidate constant. -/
def note (b) := (D.panel W).squeeze D.δ (D.paint W b)

lemma ready (b : TiltInt p) : (palette D.tint b).Ready (aux D.t) :=
  palette_ready (t := aux D.t) (p := p) D.tint_pos.le D.color_ok b

lemma paint_bound (b f) :
    D.paint W b ❯ f ∈ (D.panel W).deg D.color := by
  simpa only [palette_width] using! (D.ready b).interp_deg W f

lemma paint_van (b f i) :
    D.paint W b ❯ f - ink i • f ∈ (D.panel W).van (bud (b - digit i)).val D.tint :=
  (D.ready b).interp_van W f i

lemma paint_central {u : Track} (ne : (aux D.t).key ≠ u.key) (b) :
    (W.pad u).Central (D.paint W b) :=
  (D.ready b).central W ne


lemma note_links {W' : Window p C} {z : W.room ⟶ W'.room}
    (hz : (D.panel W).Matches (D.panel W') z) (b) :
    Links z (D.note W b) (D.note W' b) :=
  hz.squeeze D.δ ((D.ready b).links W hz)

lemma note_comm {a} (ha : (D.panel W).Central a) (b) :
    Commute a (D.note W b) :=
  links_comm.mp (D.note_links W ha.matches b)

lemma note_central {u : Track} (ne : (aux D.t).key ≠ u.key) (b) :
    (W.pad u).Central (D.note W b) :=
  fun _ ha => (D.note_comm W (W.pad_separate ne.symm ha) b).symm

lemma note_digit (i) : D.note W (digit i) = (ink i : End W.room) := by
  refine act_ext fun x => Console.rack_value .top D.positive ((D.panel W).central_int (ink i))
    ?_ (mem_top x)
  intro f _ hf
  have h := D.paint_van W (digit i) f i
  rw [sub_self,map_zero] at h
  have z := (D.panel W).mem_van.mp (mem_of_le ((D.panel W).van_anti _ D.tint_lb) h)
  change (D.panel W).low _ ❯ _ = 0 at z
  rwa [mul_act,intCast_act,← sub_eq_zero,
    ← (D.panel W).mem_deg.mp (Plane.zsmul_mem (ink i) hf), ← map_sub]

@[simp] lemma note_zero : D.note W 0 = 0 := by simpa using D.note_digit W 0
@[simp] lemma note_one : D.note W 1 = 1 := by simpa using D.note_digit W 1


lemma paint_add_one (hp : (p : End W.room) = 0) (b)
    {f} (hf : f ∈ (D.panel W).deg D.color) :
    D.paint W (b+1) ❯ f = D.paint W b ❯ f + f := by
  refine (D.ready (b+1)).interp_unique W ⟨?_,?_⟩
  · rw [palette_width]
    exact Subobject.add_mem _ (D.paint_bound W ..) hf
  intro i
  change _ - ink i • f ∈ (D.panel W).van (bud (b+1-digit i)).val D.tint
  have h := D.paint_van W b f (i-1)
  rw [map_sub digit,map_one,sub_sub_eq_add_sub,
    ← ink_smul hp,map_sub (inkHom hp),map_one,sub_act,one_act,ink_smul,
    sub_sub_eq_add_sub] at h
  exact h

lemma note_add_one (hp : (p : End W.room) = 0) (b) :
    D.note W (b+1) = D.note W b + 1 := by
  rw [← sub_eq_iff_eq_add',note,note,← Console.squeeze_sub]
  refine act_ext fun x => Console.rack_value .top D.positive (fun _ _ => Commute.one_left _) ?_
    (mem_top x)
  intro f _ hf
  have hu := D.paint_add_one W hp b
    (mem_of_le ((D.panel W).deg_mono (D.δ_le.trans (D.cost_lb.trans D.color_lb))) hf)
  rw [mul_act,sub_act,hu,add_sub_cancel_left,(D.panel W).mem_deg.mp hf,one_act]


/-- Efficient regime on V. -/
structure Fast (V : Subobject W.room) : Prop where
  stable : (D.panel W).Stable V
  ne : seedOri.marker ≠ D.t.marker
  span : V ≤ W.span (aux seedOri) (Window.Gain p D.s D.R)

/-- A sufficiently wide, fresh variable for writing the stroke. -/
structure Medium (z : Ori) : Prop where
  ne : D.t.marker ≠ z.marker
  fresh : seedOri.marker ≠ z.marker
  wide : D.t.aperture ≤ z.aperture

end Dial

abbrev Window.deck (W : Window p C) (z : Ori) := W.pad (aux z)

namespace Dial.Medium

variable {D : Dial p} {z : Ori} (m : D.Medium z) (W : Window p C)

include m in
lemma apart : (aux D.t).key ≠ (aux z).key := by simpa using m.ne

def plane : Plane W := ⟨aux D.t,aux z,m.apart⟩

lemma cool : (m.plane W).Cool := ⟨fun _ => aux_σ ..,fun _ => aux_σ ..⟩

include m

lemma note (b) : (W.deck z).Central (D.note W b) :=
  D.note_central W m.apart b

lemma paint (b) : (W.deck z).Central (D.paint W b) :=
  D.paint_central W m.apart b

lemma deg (d) : (D.panel W).Stable ((W.deck z).deg d) :=
  fun _ ha _ hf => (W.pad_separate m.apart ha).deg hf

lemma van (c d) : (D.panel W).Stable ((W.deck z).van c d) :=
  fun _ ha _ hf => (W.pad_separate m.apart ha).van hf

lemma order (R d) : (D.panel W).Stable (W.order (aux z) R d) :=
  W.order_stable _ _ m.apart d

lemma factors (l d) : (D.panel W).Stable (W.factors (aux z) l d) :=
  m.order W _ _


end Dial.Medium

/-- Input degree for interpolation, in each auxiliary variable. -/
def Dial.stop (_D : Dial p) (z : Ori) := z.aperture / 4

namespace Dial.Medium
variable {D : Dial p} {z : Ori} (m : D.Medium z)
include m

lemma le_stop : D.s ≤ D.stop z := by
  unfold stop
  linarith [m.wide,D.wide',D.breadth_lb,D.pos]

lemma below {W : Window p C} {f : El W.room} {d}
    (hf : f ∈ (W.deck z).deg d) (hd : d ≤ D.s) :
    f ∈ (W.deck z).deg (D.stop z) :=
  mem_of_le ((W.deck z).deg_mono (hd.trans m.le_stop)) hf

end Dial.Medium
end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
