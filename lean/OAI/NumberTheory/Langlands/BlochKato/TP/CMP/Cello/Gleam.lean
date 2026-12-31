module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Cloud
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Count

/-!
# Bucketing a ray

Build the filtration by adding buckets. At a one-bucket step, on
each live face the corresponding quotient is naturally the Ast
measurement at the peak query of that bucket, with the free leaves
playing no part in the lower boundary conditions.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


open Bucket
open scoped Classical

variable {E : Point} {X : Sys E.R Area} {D : Deck} {A : Pack D}
  {i j : Tab D} {b : Bucket A}

namespace SQ

variable {M : Ob E.R}

structure Attached (u v : SQ E.R M) : Prop where
  num : u.num ≤ v.num
  den : u.den ≤ v.den
  inj : ∀ x ∈ u.num, x ∈ v.den → x ∈ u.den
  lift : ∀ y ∈ v.num, ∃ x ∈ u.num, x - y ∈ v.den

lemma Attached.length {u v : SQ E.R M} (h : u.Attached v) :
    E.length u.ob ≤ E.length v.ob :=
  E.length_le_of_injective _ (SQ.incl_inj ⟨h.num,h.den⟩ h.inj)

end SQ

namespace Seat

variable {toll : ℝ} (a : Seat D toll)

abbrev set (A : Pack D) (o : Bool) := {b : Bucket A | a.d.Admits o b}

abbrev Cut (o : Bool) :=
  Segments.Part (a.set A o)

abbrev Next (o : Bool) :=
  Segments.Next (a.set A o)

def slice (o : Bool) (s : Set (Bucket A)) (i : Tab D) : Grid A i.face :=
  {q | a.d.Wanted o q ∧ a.d.bucket q ∈ s}

variable {a} {o : Bool} {s : Set (Bucket A)}

lemma slice_set : a.slice o (a.set A o) i = a.grid A i.face (.shade o) := by
  ext
  rw [grid_shade]
  exact ⟨fun h => h.1,fun h => ⟨h,h.admits i.sub⟩⟩

lemma slice_finite : (a.slice o s i).Finite :=
  (a.d.finite_x _ _).subset (fun _ h => h.1.x)

lemma slice_low (h : a.Cut o s) : IsLowerSet (a.slice o s i) :=
  fun _ _ le k => ⟨k.1.lower le,
    h.low ((k.1.lower le).admits i.sub) (a.d.bucket_mono le) k.2⟩

lemma slice_proj (h : a.Cut o s) (l : j ≤ i) (ai : A.U ⊆ i.face) :
    ∀ q ∈ a.slice o s j, q.project i.face ∈ a.slice o s i :=
  fun _ k => ⟨k.1.project ai l,h.low ((k.1.project ai l).admits i.sub)
    (a.d.bucket_project _ (Tab.inc l)) k.2⟩

lemma slice_off (dud : ¬b.Live a.d i.face) :
    a.slice o (insert b s) i ⊆ a.slice o s i := by
  rintro q ⟨w,(rfl|k)⟩
  · exact (dud (Matches.live rfl i.sub (w.x.pack A.root))).elim
  · exact ⟨w,k⟩

lemma slice_fringe (h : a.Next o s b) (hl : b.Live a.d i.face) :
    Fringe (a.slice o s i) (b.peak i.face) b.fixed := by
  have ad : a.d.Admits o b := h.mem
  intro q le
  have w := (ad.peak hl).lower le
  constructor
  · intro k
    by_contra! neg
    have e := ((ad.block hl).mpr ⟨le,fun j hj =>
      (Vec.val_le le j).eq_or_lt.resolve_right (neg _ (hl.fixed hj) hj)⟩).2
    exact h.fresh (e ▸ k.2)
  · rintro ⟨j,_,hf,lt⟩
    exact ⟨w,h.pred (w.admits i.sub) (lt_of_le_of_ne
      ((a.d.bucket_mono le).trans_eq (ad.matches_peak hl))
      (fun e => lt.ne (((ad.block hl).mp ⟨w,e⟩).2 j hf)))⟩

end Seat

namespace Bucket

def gloss (b : Bucket A) := (b.peak D.base).wind
def matte (b : Bucket A) := (b.peak D.base).paper b.fixed

variable {d : Dial D} {I : Finset ℕ} {n : ℕ}

lemma peak_base (hl : b.Live d I) (n : ℕ) :
    b.peak I n = b.peak D.base n := by
  by_cases hn : n ∈ A.leaves I
  · rw [peak_apply _ hn, peak_apply _ (A.leaves_mono hl.sub hn)]
  rw [Vec.outside _ hn]
  by_cases hb : n ∈ A.leaves D.base
  · rw [peak_apply _ hb,val_bot (not_ne_iff.mp fun nz =>
      hn (hl.fixed (mem_fixed.mpr ⟨hb,nz⟩)))]
    rfl
  rw [Vec.outside _ hb]

lemma gloss_eq (hl : b.Live d I) :
    b.gloss = (b.peak I).wind :=
  funext fun n => congrArg (A.oil.spot n) (peak_base hl n).symm

lemma matte_eq (hl : b.Live d I) :
    b.matte = (b.peak I).paper b.fixed := by
  funext n
  rw [matte,Query.paper,Pigment.paper,Query.paper,Pigment.paper,peak_base hl]

lemma gloss_mass (hf : n ∈ b.free d) : (b.gloss n).mass = 1 := by
  change (A.oil.spot n (b.peak D.base n)).mass = 1
  rw [peak_apply _ (free_leaf hf),val_bot (mem_free.mp hf).2]
  exact A.oil_free n

lemma matte_free (hf : n ∈ b.free d) : b.matte n = 0 :=
  A.oil.paper_not (fun h => (mem_fixed.mp h).2 (mem_free.mp hf).2)

lemma chip (hf : n ∈ b.fixed) :
    (b.gloss n).mass - (b.matte n).mass = (b.valAt n).mass := by
  rw [matte, Query.paper, A.oil.paper_mem (show n ∈ (b.fixed:Set ℕ) from hf)]
  change (A.oil.spot n (b.peak D.base n)).mass - _ = _
  rw [peak_apply _ (mem_fixed.mp hf).1,← A.oil.fade_add,Win.mass_add,
    add_sub_cancel_left]
  exact A.oil_dash_mass ..

lemma mass_eq (hl : b.Live d I) : weight I A.r b.gloss b.matte = b.mass := by
  change ∏ n ∈ A.leaves I, _ = _
  rw [← Finset.prod_subset hl.fixed]
  · exact Finset.prod_congr rfl fun _ hf => chip hf
  · intro n hn hnf
    have hf := (hl.cases hn).resolve_left hnf
    rw [gloss_mass hf,matte_free hf,Win.mass_zero, sub_zero]

end Bucket

namespace Run

variable {c : Run X D} {a : Seat D c.toll} {o : Bool} {s : Set (Bucket A)}

def haze (h : a.Cut o s) : Cloud X A where
  k i := c.night A i.face a.z (a.slice o s i)
  out n _ _ k := (n k.1.x.pack).elim
  send l ai _ := c.night_proj (Tab.inc l) (ai A.root) (Seat.slice_proj h l ai)

private lemma ext {u v : Cloud X A} (k : ∀ i, u.k i = v.k i) : u = v := by
  cases u
  cases v
  congr
  exact funext k

lemma haze_set : haze (Segments.self (a.set A o)) = c.mist A a (.shade o) :=
  ext (fun i => congrArg (c.night A i.face a.z) Seat.slice_set)

lemma haze_empty : haze (Segments.empty (a.set A o)) = ⊤ :=
  ext (fun _ => top_unique fun _ _ _ h => h.2.elim)

lemma haze_le (h : a.Next o s b) : haze h.new ≤ haze h.old :=
  fun _ => c.earlier (fun _ k => ⟨k.1,.inr k.2⟩) le_rfl

abbrev film (h : a.Next o s b) := (haze h.new).band (haze h.old)

lemma film_off (h : a.Next o s b) (dud : ¬b.Live a.d i.face) :
    Subsingleton ((film h).val i) :=
  Cloud.zero _ _ (c.earlier (Seat.slice_off dud) le_rfl)

def eye (c : Run X D) (a : Seat D c.toll) (b : Bucket A) :=
  A.read c.toll a.z b.charge

section

variable (ad : a.d.Admits o b) (hl : b.Live a.d i.face)
include ad hl

lemma tally : c.Meter a.z (b.peak i.face) :=
  c.meter i.sub _ ((Seat.grid_shade o).mpr (ad.peak hl))

lemma eye_eq : c.eye a b = c.depth a.z (b.peak i.face) := by
  rw [eye,depth,(ad.matches_peak hl).charge_eq hl]

lemma eye_high : ↑c.toll ≤ c.eye a b := by
  rw [eye_eq ad hl]
  exact (tally ad hl).depth_high

lemma eye_paired (ne : c.eye a b ≠ ⊤) :
    c.a.Paired i.face A.r b.gloss b.matte := by
  rw [gloss_eq hl,matte_eq hl]
  exact (tally ad hl).paired _ (eye_eq ad hl ▸ ne)

end

lemma film_attach (h : a.Next o s b) (hl : b.Live a.d i.face) :
    ((haze h.new).quo (haze h.old) i).Attached
      (c.ast hl.root b.gloss b.matte (c.eye a b)) := by
  have ad : a.d.Admits o b := h.mem
  have low := Seat.slice_low (i:=i) h.old
  have f := Seat.slice_fringe h hl
  have m := tally ad hl
  have e := ad.matches_peak hl
  rw [gloss_eq hl,matte_eq hl,eye_eq ad hl]
  constructor
  · exact m.dark low f
  · exact fun _ k => c.mem_night.mp k hl.root _ ⟨ad.peak hl,.inl e⟩
  · intro x k u
    refine c.mem_night.mpr ?_
    rintro hr q ⟨w,(p|p)⟩
    · have matchq : b.Matches a.d q := p
      have qle := matchq.le_peak hl
      rw [depth, matchq.charge_eq hl, ← e.charge_eq hl]
      exact c.clear.thin (c.wind_tight (b.peak i.face))
        (fun n _ => A.oil.spot_mono n (Vec.val_le qle n)) u
    · exact c.mem_night.mp k hr q ⟨w,p⟩
  · intro x k
    obtain ⟨y,z,d⟩ := m.lift_dark (hr:=hl.root) Seat.slice_finite low f k
    exact ⟨y,c.earlier .rfl le_top z,d⟩

end Run

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
