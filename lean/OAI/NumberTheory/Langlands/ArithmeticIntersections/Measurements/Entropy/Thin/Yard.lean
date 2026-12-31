module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Thin.Policy
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Thin.Tendril
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Warm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Roll
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Table
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Thin.Press

/-!
# Reserve and jobs

Each job uses one lane from each of a group of terminals
at a common site, meeting all request specifications.
Use a motion condition to account for the fact that only
whole multi-lane terminals, not individual lanes,
come with a motion certificate. No requirement that
different jobs be co-located in general.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Thin
open PF Desk NumberField Filter
open scoped Topology
open Real (log)

set_option autoImplicit false

variable {I J L : Type} {r : I → Request}

structure Job (r : I → Request) (L : Type) where
  c : Clock
  y : ∀ i, Tendrils (r i) L
  e : ∀ i, (r i).idx → ℝ

def Job.act (j : Job r L) (b : Tasks r) : Actor L where
  b := ⟨j.c, ((r b.1).bin b.2).s⟩
  x := info (j.y b.1 b.2)
  e := j.e b.1 b.2

variable [VerticalSystem] {V : Venue} [Finite L] [Nonempty L] [Fintype I] [Fintype J]

def Job.Met (j : Job r L) (A : Stack V L) :=
  ∀ (w : View V) (i), Thrives w (focus A j.c) (j.y i)

def Job.lower (j : Job r L) := ∑ i, (r i).lower (j.e i)

/-- Stream target using asking speed. -/
def speed (t : ℝ) (b : Tasks r) := t * ((r b.1).bin b.2).A

/-- Eligible reserve condition: lanes held, and a full-price
motion supported by the lane records at target speeds. -/
structure Mobilized (A : Stack V L) (job : J → Job r L) : Prop where
  pin j b : Pin A ((job j).act b).b ((job j).act b).x
  motions (t : ℝ) : ∃ d : Drift L, Ready A d.cast ∧
    d.slope = (∑ j, ∑ᶠ b, speed t b * ((job j).act b).e) ∧
    ∀ s : Raster V L,
      (∀ j b, stream ((job j).act b).b ((job j).act b).x (speed t b) ≤ s) →
      ∀ a x, (a,x) ∈ d → stream a.b a.x x ≤ s

structure Yard (V : Venue) [Fintype I] (r : I → Request) (J L : Type)
    [Finite L] [Nonempty L] [Fintype J] where
  A : Stack V L
  job : J → Job r L
  met j : (job j).Met A
  mobilized : Mobilized A job

namespace Yard

variable (D : Yard V r J L)

def lower := ∑ j, (D.job j).lower

def sites (σ : Scale) (j) := (D.job j).c.read σ

lemma sound : Sound D.A := by
  obtain ⟨_,h,_⟩ := D.mobilized.motions 0
  exact h.sound

lemma sites_sparse : Sparse D.sites :=
  (show ∀ᶠ n in atTop, ∀ j, Scale.Uses n (D.job j).c.read from eventually_all.mpr
    (fun j => (D.job j).c.sparse)).mono fun _ h _ _ k => funext fun j => h j k

lemma sites_add (σ δ) : D.sites (σ + δ) = D.sites σ + D.sites δ :=
  funext fun _ => map_add _ _ _

lemma sites_smul (σ) (t : ℝ) : D.sites (t • σ) = t • D.sites σ :=
  funext fun _ => map_smul _ _ _

def sprig (j : J) (i : I) (t : ℝ) : Pad V L :=
  record (V.ap.site (t • (r i).v)) (info (spiral ((D.job j).y i)))

lemma sprig_at (σ d j i) : (D.sprig j i 0).vert (D.sites σ j) ≤ D.A σ d := by
  rw [sprig,vert_record,zero_smul,V.ap.site_zero]
  let g := D.job j
  let u : Book V.N := higher (D.sites σ j) 0
  apply (record_mono u (spiral_le (g.y i))).trans
  refine join_all (P := fun x => record u x ≤ D.A σ d) (by simp)
    (by simp +contextual) (fun k => ?_)
  have a := D.mobilized.pin j ⟨i,k⟩ σ d
  simpa [Job.act, u, sites, g, Post.send, axis, Post.time,higher] using a


/-- Reserve with sprigs (summed copies). -/
def shoot (σ d t) := D.A σ d ⊔ plates (D.sites σ) fun j => ⨆ i, D.sprig j i t

lemma shoot_zero (σ d) : D.shoot σ d 0 = D.A σ d := by
  unfold shoot plates
  simp only [Pad.vert_iSup]
  exact sup_eq_left.mpr (iSup_le fun j => iSup_le fun i => D.sprig_at σ d j i)

lemma shoot_nice (σ) {d} (hd : d ≤ 0) {t} (ht : 0 ≤ t) : (D.shoot σ d t).Nice :=
  (D.sound.nice σ d hd).sup
    (plates_ok (a := fun j t => ⨆ i, D.sprig j i t) (fun _ => .iSup fun _ => .dot _ _ _) _ ht)

def billTask (t : ℝ) (b : Tasks r) := t * (r b.1).run b.2

def fare (r : I → Request) (J : Type) [Fintype J] (t : ℝ) :=
  ∑ᶠ b : J × Tasks r, billTask t b.2


lemma slope (t) :
    (∑ j, ∑ᶠ b, speed t b * ((D.job j).act b).e) - fare r J t = t * D.lower := by
  let : ∀ i, Fintype (r i).idx := fun _ => Fintype.ofFinite _
  simp only [Tasks,Fintype.sum_sigma, fare, Fintype.sum_prod_type, billTask,
    speed,Job.act,lower,Job.lower, Request.lower,finsum_eq_sum_of_fintype,Finset.mul_sum,
    mul_sub,mul_assoc,Finset.sum_sub_distrib]

def reach (t : ℝ) (b : J × Tasks r) : Raster V L :=
  stream ((D.job b.1).act b.2).b ((D.job b.1).act b.2).x (speed t b.2)

def shots (t : ℝ) : Raster V L := fun σ => D.shoot σ 0 t

section Views
variable [SaveAPI] {E} (v : ∀ i, (r i).Valid E) (w : View V) (p : w.p ∈ E)
include v p

lemma fares {t} (ht : 0 ≤ t) :
    w.Covers (D.shots t) (⨆ b, D.reach t b) (fare r J t) := by
  refine View.Covers.iSup ?_
  rintro ⟨j,i,k⟩
  let u := (D.job j).c
  let s := (D.shots t).vert (-u.read)
  have y := (D.met j w i).more (w.free (s := s)
    (fun σ => Pad.vert_mono (le_sup_left (b := _)) _))

  have k0 : w.Free s (still (D.sprig j i t)) := by
    apply (w.covers_vert_iff ..).mp
    apply w.free
    intro σ
    exact le_sup_of_le_right (le_iSup_of_le j (Pad.vert_mono
      (le_iSup (fun i => D.sprig j i t) i) _))
  unfold reach
  rw [stream_eq, w.covers_vert_iff]
  exact y.chase (v i) p ht k0 k

end Views
section Views
variable [SaveAPI] {E} (v : ∀ i, (r i).Valid E) (w : DView V) (p : w.p ∈ E)
include v p

lemma hot {t} (ht : 0 ≤ t) (hw : Warm D.A w) :
    Reaches through (fun σ => (D.shoot σ 0 t).heat w.p (w.i σ) -
      (D.A σ 0).heat w.p (w.i σ)) (t * D.lower) := by
  let s := D.shots t ⊔ ⨆ b, D.reach t b
  obtain ⟨d,g,e,h⟩ := D.mobilized.motions t
  have k := g.charge hw rfl
    s (le_trans (show plate D.A ≤ D.shots t from fun _ => le_sup_left) le_sup_left)
    (h _ (fun j b => le_sup_of_le_right (le_iSup (D.reach t) (j,b))))
  rw [e] at k
  intro ε he
  filter_upwards [k _ (half_pos he),(D.fares v w.view p ht).keep.eventually _ (half_pos he)]
    with σ lo hi
  have h := lo.trans (Probe.price_mono hi)
  rw [Probe.price_shift] at h

  change _ ≤ ((D.shoot σ 0 t).pack w.p (w.i σ)).price + _ at h
  rw [(D.shoot_nice _ le_rfl ht).sample_eq, ← EReal.coe_add,EReal.coe_le_coe_iff] at h
  linarith [D.slope t]

end Views
end Yard

end Thin

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
