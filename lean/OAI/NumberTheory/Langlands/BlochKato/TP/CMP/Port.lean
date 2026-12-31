module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.RaftMap
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Peg
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Fog

/-!
# The star slot and its meromorphic raft

A `Port` realizes the localization of a slot for all simultaneous pin
shifts on the active axes. It also gives embeddings when we use just
one axis (the root). With guards on root pins for the other active axes,
these twists are cofinal. The resulting one-axis rafts give the convenient
matches API across depth changes. Works also when passing to modified
fabrics in the same meromorphic space.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {R : Type} [Ring R]

/-- Slot at the depth vector on axis `i`. -/
abbrev Hold (F : Fabric R (Paint K)) (k : Set (Paint K)) (i : ℕ) (d : Holes) :=
  F.slot k (-drip K i d)

/-- Realization of the localized slot with a designated active root axis. -/
structure Port (F : Fabric R (Paint K)) (k : Set (Paint K)) (Z : DC R)
    (s : Finset ℕ) (i : ℕ) extends Fog F k Z where
  good : toFog.Good (mist K s)
  here : i ∈ s

namespace Port

variable {F F' : Fabric R (Paint K)} {k k' : Set (Paint K)} {Z Z' : DC R}
  {s s' : Finset ℕ} {i j : ℕ} (r : Port F k Z s i)

lemma inj {d} (hd : Pegs K s d) : Function.Injective (r.emb d).f := r.good.inj hd
lemma up {d e} (hd : Pegs K s d) (he : Pegs K s e) (h : d ≤ e) (x) :
    (r.emb e).f ((F.up k h).f x) = (r.emb d).f x := r.good.up hd he h x

lemma mono {d e} (hd : Pegs K s d) (he : Pegs K s e) (h : d ≤ e) :
    r.strand d ≤ r.strand e := r.good.mono hd he h

def raft : Raft Z (Hold F k i) where
  inc d := r.emb (-drip K i d)
  anti := fun _ _ h => r.mono (Pegs.drip r.here _).neg (Pegs.drip r.here _).neg
    (neg_le_neg (drip_mono _ _ h))

def reroot (h : j ∈ s) : Port F k Z s j := ⟨r.toFog,r.good,h⟩

/-- Shift guaranteed on all strands of this port. -/
structure Gain (c : Paint K) : Prop where
  pegs : Pegs K s c
  step : ∀ {d}, Pegs K s d → r.strand d ≤ r.strand (d+c)

/-- Single-place pin propagation along active axes. -/
def Joined : Prop :=
  ∀ j ∈ s, ∀ (v : VPlace) x, 0 ≤ x →
    ∃ y, r.Gain (drip K i (Finsupp.single v y) - drip K j (Finsupp.single v x))

lemma gain {c} (hc : Pegs K s c) (n : 0 ≤ c) : r.Gain c :=
  ⟨hc, fun hd => r.mono hd (hd.add hc) (le_add_of_nonneg_right n)⟩

lemma gain_zero : r.Gain 0 := r.gain .zero le_rfl

lemma gain_guard {p g} (hp : Pegs K s p) (hg : Pegs K s g) (n : 0 ≤ p)
    (h : F.Guard (insert p k) g) : r.Gain (g - p) := by
  refine ⟨hg.sub hp, ?_⟩
  intro d hd
  rw [← add_sub_assoc]
  rintro _ ⟨x, rfl⟩
  have le : d ≤ d + g := le_add_of_nonneg_right h.nonneg
  have eq : (F.cut k p _).f ((F.up k le).f x) = 0 := by
    unfold Fabric.cut
    rw [F.res_up]
    exact h.zero _ le_rfl _
  obtain ⟨y,m⟩ := (F.exact_cut k n _ _).mp eq
  exact ⟨y, by rw [← r.up ((hd.add hg).sub hp) (hd.add hg) (sub_le_self _ n), m,
    r.up hd (hd.add hg)]⟩

variable {r} {a b : Paint K}

lemma Gain.add (ha : r.Gain a) (hb : r.Gain b) : r.Gain (a+b) where
  pegs := ha.pegs.add hb.pegs
  step hd := by
    rw [← add_assoc]
    exact (ha.step hd).trans (hb.step (hd.add ha.pegs))

lemma Gain.mono (ha : r.Gain a) (p : Pegs K s b) (le : a ≤ b) : r.Gain b := by
  simpa using ha.add (r.gain (p.sub ha.pegs) (sub_nonneg.mpr le))

lemma Gain.le {a b} (ha : r.Gain (b-a)) (p : Pegs K s a) :
    r.strand a ≤ r.strand b := by simpa using ha.step p

namespace Joined

variable (h : r.Joined)
include h

lemma swap (hj : j ∈ s) (d : Holes) :
    ∃ e : Holes, r.Gain (drip K i e - drip K j d) ∧ ∀ v, d v ≤ 0 → e v = 0 := by
  induction d using Finsupp.induction with
  | zero => exact ⟨0, by simpa using r.gain_zero, by simp⟩
  | single_add v x d hv _ ih =>
    obtain ⟨e,g,m⟩ := ih
    have p : ∃ y, r.Gain (drip K i (Finsupp.single v y) - drip K j (Finsupp.single v x)) ∧
        (x ≤ 0 → y = 0) := by
      rcases le_or_gt x 0 with n|n
      · refine ⟨0, r.gain ((Pegs.drip r.here _).sub (Pegs.drip hj _)) ?_, fun _ => rfl⟩
        rw [sub_nonneg, Finsupp.single_zero, map_zero]
        simpa using drip_mono K j (Finsupp.single_le_single (i:=v) |>.mpr n)
      · obtain ⟨y,f⟩ := h j hj v x n.le; exact ⟨y,f,fun l => (n.not_ge l).elim⟩
    obtain ⟨y,f,l⟩ := p
    refine ⟨Finsupp.single v y + e, ?_, ?_⟩
    · rw [map_add,map_add,add_sub_add_comm]; exact f.add g
    · simp only [Finsupp.notMem_support_iff] at hv
      intro w
      rcases eq_or_ne v w with rfl|ne
      · simpa [hv, m v hv.le] using l
      · simpa [ne] using m w

lemma reach (p : Pegs K s a) : ∃ d, r.Gain (drip K i d - a) := by
  induction p with
  | zero => exact ⟨0, by simpa using r.gain_zero⟩
  | @cons j c hj _ pin ih =>
    obtain ⟨d,g⟩ := ih
    obtain ⟨f,m⟩ := jet_cofinal pin
    obtain ⟨e,k,-⟩ := h.swap hj f
    refine ⟨e+d, ?_⟩
    rw [map_add, add_sub_add_comm]
    exact (k.mono ((Pegs.drip r.here _).sub (Pegs.tack hj pin))
      (sub_le_sub_left (tack_mono K j m) _)).add g

lemma cover (z : Z) : ∃ d, z ∈ r.raft.box d := by
  obtain ⟨a,p,x,rfl⟩ := r.good.cover z
  obtain ⟨d,g⟩ := h.reach p
  refine ⟨-d, ?_⟩
  change _ ∈ r.strand _
  rw [map_neg, neg_neg]
  exact g.le p ⟨x,rfl⟩

end Joined

variable (r) (r' : Port F' k' Z' s' j)

/-- Meromorphic arrow with fee. -/
structure Fare (α : Z ⟶d Z') (a : Paint K) : Prop where
  axes : s ⊆ s'
  fee : Pegs K s' a
  travels : ∀ {d}, Pegs K s d → r.strand d ≤ (r'.strand (d+a)).comap α.f

lemma fare_id : r.Fare r Z.id 0 where
  axes := by rfl
  fee := .zero
  travels _ := by rw [add_zero]; exact fun _ h => h

/-- Arrow over an ambient map. -/
def Fits (α : Z ⟶d Z') {d e}
    (u : F.slot k d ⟶d F'.slot k' e) :=
  ∀ x, α.f ((r.emb d).f x) = (r'.emb e).f (u.f x)

namespace Fare

variable {r r'} {α : Z ⟶d Z'} (f : r.Fare r' α a)
include f

lemma comp {F'' : Fabric R (Paint K)} {k''} {Z'' : DC R} {s'' j'}
    {r'' : Port F'' k'' Z'' s'' j'} {β : Z' ⟶d Z''} (g : r'.Fare r'' β b) :
    r.Fare r'' (β.comp α) (a+b) where
  axes := f.axes.trans g.axes
  fee := (f.fee.widen g.axes).add g.fee
  travels p := by
    rw [← add_assoc]
    exact fun _ h => g.travels ((p.widen f.axes).add f.fee) (f.travels p h)

lemma gain (g : r'.Gain b) : r.Fare r' α (a+b) where
  axes := f.axes
  fee := f.fee.add g.pegs
  travels p := by
    rw [← add_assoc]
    exact fun _ h => g.step ((p.widen f.axes).add f.fee) (f.travels p h)

lemma sends {d e} (p : Pegs K s d) (g : r'.Gain (e-(d+a))) :
    r.strand d ≤ (r'.strand e).comap α.f :=
  fun _ h => g.le ((p.widen f.axes).add f.fee) (f.travels p h)

/-- Paying the fee across depth vectors also works locally at each place. -/
lemma moves (h : r'.Joined) {d e : Holes}
    (g : r'.Gain (drip K i d - drip K j e - a)) (v) :
    r.raft.Moves r'.raft α v (d v) (e v) := by
  rintro x ⟨d', l, hx⟩
  obtain ⟨b,m,w⟩ := h.swap (f.axes r.here) (d-d')
  refine ⟨e-b, by simp [w v (by simpa)], ?_⟩
  exact f.sends (Pegs.drip r.here d').neg (e:=-drip K j (e-b)) (by
    convert g.add m using 1; rw [map_sub,map_sub]; abel) hx

lemma zero (h : r'.Joined) (n : a = 0) (v) : r.raft.Moves r'.raft α v 0 0 :=
  f.moves h (d:=0) (e:=0) (by simpa [n] using r'.gain_zero) v

lemma same (h : r'.Joined) (n : a = 0) (eq : i = j) (v t) :
    r.raft.Moves r'.raft α v t t := by
  simpa using f.moves h (d:=Finsupp.single v t) (e:=Finsupp.single v t)
    (by subst j; simpa [n] using r'.gain_zero) v

lemma bound (h : r'.Joined) (h' : (r'.reroot (f.axes r.here)).Joined) :
    r.raft.Bound r'.raft α := by
  intro v t
  obtain ⟨d,p⟩ := h'.reach ((Pegs.drip r'.here (Finsupp.single v t)).add f.fee)
  refine ⟨d v, ?_⟩
  have g : r'.Gain (drip K i d - drip K j (Finsupp.single v t) - a) := by
    rw [sub_sub]; exact ⟨p.pegs, p.step⟩
  simpa using f.moves h g v

end Fare

end Port
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
