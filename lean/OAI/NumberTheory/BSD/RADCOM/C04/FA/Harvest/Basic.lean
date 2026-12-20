module

public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Harvest
public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Harvest.Width
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Part
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic

/-!
# Bundles and cuts at padded widths
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.FA.Orchard

open Filter Sheet OAI.NumberTheory.HeckeWeil.AR
open scoped Topology

variable {V : Coh} [V.Zonal] {P : GoodSet} {E : Curve}
variable (o : Orchard V P E)
variable {X Y Z : Width} {e f : TI} {v : QRow ℕ}

def line (X : Width) : Lineup o.B :=
  fun i => {J := i.Slots X, base := fun j => (o.D i).stem (i.idx X j)}

/-- Tape object. -/
def obj (X : Width) : V.C.Ob := o.R.obj (o.line X)

abbrev gen (X : Width) := V.η.ob (o.obj X)

def shift (X Y : Width) (e : TI) : (o.line X).IndexMap (o.line Y) :=
  fun i => i.shift X Y e

/-- Step arrow. -/
def arr (X Y : Width) (e : TI) : V.C.Arr := o.R.arr (o.line X) (o.line Y) (o.shift X Y e)

abbrev Bits (X : Width) := ∀ i : Plan, i.Slots X → (o.B i).L

/-- Bits represent a generic cut. -/
def Shows (X : Width) (x : o.Bits X) (a : V.G.Cut) : Prop :=
  o.R.Cut (o.line X) x a

/-- The cut represented, when it exists. -/
def kernel (X : Width) (x : o.Bits X) := o.R.cut (o.line X) x


/-- Use the arena with the expected parameters. -/
def field (X : Width) (i : Plan) (j : i.Slots X) : Arena (o.B i).L :=
  { (o.D i).arena i.t (o.B i).cost (o.B i).δ (i.idx X j) with
    w := X.2
    ρ := i.t.scale * density X.1 }

def bases (X : Width) : o.Bits X := (o.line X).base

lemma field_eq {i j} (h : Indexed E i.t X (i.idx X j)) :
    o.field X i j = (o.D i).arena i.t (o.B i).cost (o.B i).δ (i.idx X j) := by
  rw [field, Diagram.arena, h.w, h.ρ]

include o in
lemma index_of_legal {p : Triple} {x} (h : TI.Legal (· ∈ P) p.axes x) : p.Index E x :=
  ⟨h.wi, h.di.mono (fun _ => o.good)⟩

lemma indexed (hx : Allowed X) :
    ∀ᶠ i : Plan in o.U, ∀ j, Indexed E i.t X (i.idx X j) := by
  filter_upwards [o.pace.fits hx] with i hi j
  exact ⟨o.index_of_legal (hi.legal j), hi.A j, hi.w j⟩

lemma index (he : AllowedStep P e) : ∀ᶠ i : Plan in o.U, i.t.Index E e := by
  obtain ⟨s, he⟩ := he
  filter_upwards [o.pace.axes s] with i hi
  exact o.index_of_legal (he.mono hi)

lemma probe (hv : v.Primitive) : ∀ᶠ i : Plan in o.U, Probe i.t.axes v := by
  obtain ⟨s, hc⟩ := v.exists_cols
  filter_upwards [o.pace.axes s] with i hi
  exact ⟨hv, hc.mono hi⟩


lemma limits (hx : Allowed X) (r : ℝ) :
    Tendsto (fun i : Plan => ∑ _j : i.Slots X, i.t.scale * r) o.U (𝓝 r) := by
  simpa [Plan.Slots, nsmul_eq_mul, mul_assoc] using (o.pace.volume hx).mul_const r

lemma mass (hx : Allowed X) :
    Tendsto (o.line X).mass o.U (𝓝 (massAt X)) := by
  refine (o.limits hx _).congr' ?_
  filter_upwards [o.indexed hx] with i hi
  symm
  refine Finset.sum_congr rfl fun j _ => ?_
  exact ((o.ripe i).stem_len (hi j).index).trans (hi j).mass

lemma ok (hx : Allowed X) : (o.line X).Ok o.U := by
  constructor
  · filter_upwards [o.indexed hx] with i hi j
    exact (o.ripe i).stem_cost (hi j).index
  · exact (o.mass hx).isBoundedUnder_le

lemma neutral (hx : Allowed X) : V.Neutral (o.obj X) :=
  o.R.neutral (o.ok hx)

lemma rank (hx : Allowed X) : V.r (o.obj X) = massAt X :=
  tendsto_nhds_unique (o.R.rank (o.ok hx)) (o.mass hx)

lemma gen_rank (hx : Allowed X) : (o.gen X).rk = massAt X := o.rank hx

lemma stem_mono {i : Plan} {x y} (hx : i.t.Index E x) (hy : i.t.Index E y) (hle : x ≤ y) :
    (o.D i).stem x ≤ (o.D i).stem y :=
  sup_eq_right.mp (by rw [← (o.ripe i).stem_sup hx hy, sup_eq_right.mpr hle])

lemma idx_le (h : Edge P X Y e) :
    ∀ᶠ i : Plan in o.U, ∀ j, i.idx Y (o.shift X Y e i j) ≤ i.idx X j := by
  filter_upwards [o.pace.covers h] with i hi j
  rw [← hi.idx_shift]
  exact le_add_of_nonneg_right h.step.nonneg

lemma step (h : Edge P X Y e) :
    (o.line X).Step (o.line Y) o.U (o.shift X Y e) := by
  refine ⟨o.ok h.src, o.ok h.tgt, ?_⟩
  filter_upwards [o.indexed h.src, o.indexed h.tgt, o.pace.covers h, o.idx_le h] with i hx hy hc hl
  exact ⟨hc.shift_injective, fun j => o.stem_mono (hy _).index (hx _).index (hl j)⟩

lemma on (h : Edge P X Y e) : o.arr X Y e :ₒ o.obj X ⟶ o.obj Y := o.R.arr_on (o.step h)

lemma gen_mono (h : Edge P X Y e) : (V.η.arr (o.arr X Y e)).Mono := o.R.arr_mono (o.step h)

lemma id (hx : Allowed X) : o.arr X X 0 = (o.obj X).id := by
  unfold arr
  rw [show o.shift X X 0 = fun _ => _ from funext (fun i => i.shift_zero X)]
  exact o.R.arr_id (o.ok hx)


lemma comp (h : Edge P X Y e) (h' : Edge P Y Z f) :
    o.arr Y Z f ⊚ o.arr X Y e = o.arr X Z (e + f) := by
  refine (o.R.arr_comp (o.step h) (o.step h') (o.step (h.add h')) ?_).symm
  filter_upwards [o.pace.covers h, o.pace.covers h'] with i hi hi'
  exact hi.shift_add hi'

lemma square {S} (h : Edge P X Y e) (h' : Edge P Y Z f)
    (k : Edge P X S f) (k' : Edge P S Z e) :
    o.arr Y Z f ⊚ o.arr X Y e = o.arr S Z e ⊚ o.arr X S f := by
  rw [o.comp h h', o.comp k k', add_comm]

lemma shows_base (hx : Allowed X) : o.Shows X (o.bases X) (o.gen X).full :=
  o.R.base (o.ok hx)

lemma shows_kernel (hx : Allowed X) {x : o.Bits X} (r : ℝ)
    (h : ∀ᶠ i : Plan in o.U, ∀ j, o.bases X i j ≤ x i j ∧
      (o.field X i j).AtMost (x i j) (i.t.scale * r)) :
    o.Shows X x (o.kernel X x) := by
  have h : ∃ a, o.R.Cut (o.line X) x a := by
    apply o.R.exists_cut (o.ok hx)
    · filter_upwards [h] with i hi j
      exact ⟨(hi j).1, (hi j).2.1⟩
    · obtain ⟨M, hM⟩ := (o.limits hx r).isBoundedUnder_le
      exact ⟨M, (h.and hM).mono fun i hi => (Finset.sum_le_sum fun j _ => (hi.1 j).2.2).trans hi.2⟩
  rw [kernel, Relay.cut, dite_eq_left h]
  exact h.choose_spec


namespace Shows

variable {o} {x y : o.Bits X} {z : o.Bits Y} {a b : V.G.Cut}

lemma reg (h : o.Shows X x a) : V.Reg (o.obj X) a := o.R.reg h

lemma le (h : o.Shows X x a) (k : o.Shows X y b)
    (hle : ∀ᶠ i : Plan in o.U, ∀ j, y i j ≤ x i j) : a ≤ b :=
  o.R.le k h hle

lemma eq (h : o.Shows X x a) (k : o.Shows X y b)
    (he : ∀ᶠ i : Plan in o.U, ∀ j, x i j = y i j) : a = b :=
  le_antisymm (h.le k (he.mono fun _ u j => (u j).ge)) (k.le h (he.mono fun _ u j => (u j).le))

lemma map_le (h : o.Shows X x a) (k : o.Shows Y z b) (he : Edge P X Y e)
    (hle : ∀ᶠ i : Plan in o.U, ∀ j, z i (o.shift X Y e i j) ≤ x i j) :
    (V.η.arr (o.arr X Y e)).map a ≤ b :=
  o.R.map_le h k (o.step he) hle

lemma inf (h : o.Shows X x a) (k : o.Shows X y b) : o.Shows X (x ⊔ y) (a ⊓ b) :=
  o.R.sup h k

lemma sup (h : o.Shows X x a) (k : o.Shows X y b) : o.Shows X (x ⊓ y) (a ⊔ b) :=
  o.R.inf h k

lemma length (h : o.Shows X x a) :
    Tendsto ((o.line X).length x) o.U (𝓝 ((o.gen X).codim a)) :=
  o.R.length h


variable {r : ℝ}

lemma codim (h : o.Shows X x a) (hx : Allowed X)
    (he : ∀ᶠ i : Plan in o.U, ∀ j, (o.field X i j).r (x i j) = i.t.scale * r) :
    (o.gen X).codim a = r := by
  refine tendsto_nhds_unique (h.length.congr' ?_) (o.limits hx r)
  filter_upwards [he] with i hi
  exact Finset.sum_congr rfl (fun j _ => hi j)

lemma le_codim (h : o.Shows X x a) (hx : Allowed X)
    (he : ∀ᶠ i : Plan in o.U, ∀ j, i.t.scale * r ≤ (o.field X i j).r (x i j)) :
    r ≤ (o.gen X).codim a := by
  refine le_of_tendsto_of_tendsto (o.limits hx r) h.length ?_
  filter_upwards [he] with i hi
  exact Finset.sum_le_sum (fun j _ => hi j)

lemma charge (h : o.Shows X x a)
    (he : ∀ᶠ i : Plan in o.U, ∀ j, (o.field X i j).AtMost (x i j)
      ((o.field X i j).r (x i j) * r)) :
    V.qdeg (o.obj X) a ≤ (o.gen X).codim a * r := by
  refine o.R.cost h ?_ (h.length.mul_const r)
  filter_upwards [he] with i hi
  rw [Lineup.length, Batch.length, Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => (hi j).2


variable {p : Nat.Primes} {F : NF} {d : ℝ}

lemma apart (h : o.Shows X x a) (k : o.Shows X y b)
    (s : Sector ⊥ (some p)) (hd : 0 < d)
    (he : ∀ᶠ i : Plan in o.U, ∀ j, (o.field X i j).Apart s (x i j) (y i j)) :
    (V.place p).spec d (o.obj X) a ⊔ (V.place p).spec d (o.obj X) b =
      ((V.place p).red d (o.obj X)).full :=
  o.R.apart h k s hd (he.mono fun _ hi j => hi j d hd)

lemma under (h : o.Shows X x a) (k : o.Shows X y b)
    (s : Sector F (some p)) (hd : 0 < d)
    (he : ∀ᶠ i : Plan in o.U, ∀ j,
      (o.field X i j).δ p _ s d (x i j) (y i j) = d * len (y i j)) :
    V.part s.zone ((V.place p).red d (o.obj X)) ((V.place p).spec d (o.obj X) a) ≤
      (V.place p).spec d (o.obj X) b :=
  o.R.under h k s hd he


lemma spec_le (h : o.Shows X x a) (k : o.Shows X y b) (hd : 0 < d)
    (he : ∀ s : Sector ⊥ (some p), ∀ᶠ i : Plan in o.U, ∀ j,
      (o.field X i j).δ p _ s d (x i j) (y i j) = d * len (y i j)) :
    (V.place p).spec d (o.obj X) a ≤ (V.place p).spec d (o.obj X) b := by
  rw [← V.sup_part_sector ⊥ ((V.place p).local_red hd.le _) ((h.reg.dom _).spec_le hd.le)]
  exact Finset.sup_le fun s _ => h.under k s hd (he s)

end Shows

variable {ι : Type} {x : ι → o.Bits X} {a : ι → V.G.Cut}

lemma exists_shows_sup (hx : Allowed X) (h : ∀ m, o.Shows X (x m) (a m)) (s : Finset ι) :
    ∃ c, o.Shows X (o.bases X ⊔ s.sup x) c := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, sup_bot_eq]
    exact ⟨_, o.shows_base hx⟩
  | @insert i s _ ih =>
    obtain ⟨c, hc⟩ := ih
    rw [Finset.sup_insert, sup_left_comm]
    exact ⟨_, (h i).inf hc⟩

lemma verdant [Fintype ι] (hx : Allowed X) (h : ∀ m, o.Shows X (x m) (a m))
    {p : Nat.Primes} (s : Sector ⊥ (some p)) {d} (hd : 0 < d)
    (he : ∀ᶠ i : Plan in o.U, ∀ j, (o.field X i j).Free s (fun m => x m i j)) :
    Recovery.Verdant ((V.place p).red d (o.obj X)).full
      (fun m => (V.place p).spec d (o.obj X) (a m)) := by
  classical
  intro m
  obtain ⟨c, hc⟩ := o.exists_shows_sup hx h (Finset.univ.erase m)
  refine ⟨_, (h m).apart hc s hd ?_, fun n hn => ?_⟩
  · filter_upwards [he] with i hi j
    simp only [Pi.sup_apply, iSup_apply, Finset.sup_eq_iSup, Finset.mem_erase,
      Finset.mem_univ, and_true]
    exact hi j m
  · apply (hc.reg.dom _).mono hd.le ((h n).reg.dom _)
    exact hc.le (h n) (Eventually.of_forall (le_sup_of_le_right (α := o.Bits X)
      (Finset.le_sup (Finset.mem_erase.mpr ⟨hn, Finset.mem_univ n⟩))))

end OAI.NumberTheory.BSD.RADCOM.C04.FA.Orchard
