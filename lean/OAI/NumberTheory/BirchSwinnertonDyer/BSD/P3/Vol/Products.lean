module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Gauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Product

/-!
# Products of gauges

General constructor for the induced gauge, and its use on explicit
products.

Ordinary products here are finite. We take indexing types at level
zero to simplify universe inference.
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]

variable {U : P.C}

namespace Joint

variable {X : P.RAb} {ι : Sort*} {Y : ι → P.RAb}
variable (p : ∀ i, X ⟶ Y i) (B : ∀ i, Balls (Y i))

def ball (r : ℝ) : X.Part where
  has x := ∀ i, (B i).ball r (p i x)
  zero := by simp
  res f hx i := by
    rw [← (p i).natural]; exact ((B i).ball r).res f (hx i)
  of_loc h i := ((B i).ball r).of_loc (h.mono fun _ hx => by rw [(p i).natural]; exact hx i)

def separates : Prop :=
  ∀ ⦃U⦄ (x y : X U), (∀ i, p i x = p i y) → x = y

def exhaustive : Prop :=
  ∀ ⦃U⦄ (x : X U), Loc (fun f => ∃ r : ℝ, ∀ i, (B i).ball r (p i (X.res f x)))

def closed : Prop :=
  ∀ ⦃U⦄ (y : ∀ i, Y i U),
    (∀ r > 0, ∃ x : X U, ∀ i, (B i).ball r (y i - p i x)) →
    ∃ x : X U, ∀ i, p i x = y i

def balls (hs : separates p) (he : exhaustive p B) : Balls X where
  ball := ball p B
  ball_nonpos hr := by
    apply bot_unique
    intro U x hx
    apply hs x 0
    intro i
    simpa [(B i).ball_nonpos hr] using hx i
  neg_ball r := by
    ext U x
    change (∀ i, (B i).ball r (p i (-x))) ↔ ∀ i, (B i).ball r (p i x)
    simp
  add_ball hr hs := by
    rw [Part.add_le_iff]
    intro U x y hx hy i
    rw [(p i).app_add]
    exact (B i).add_mem hr hs (hx i) (hy i)
  sep := by
    apply bot_unique
    intro U x hx
    simp only [Part.iInf_apply] at hx
    apply hs x 0
    intro i
    rw [(p i).app_zero]
    exact (B i).eq_zero fun r hr => hx r hr i
  exhaust := top_unique fun {_} {x} _ => (Part.iSup_apply ..).mpr (he x)

theorem complete (hs : separates p) (he : exhaustive p B) (hc : closed p B)
    (hB : ∀ i, (B i).Complete) : (balls p B hs he).Complete := by
  intro U x r hr hm hb
  choose y hy using fun i => hB i (fun n => p i (x n)) r hr hm
    (fun n => by rw [← (p i).app_sub]; exact hb n i)
  obtain ⟨z, hz⟩ := hc y fun t ht => by
    obtain ⟨n, hn⟩ := ((tendsto_sum_nat_add r).eventually (gt_mem_nhds ht)).exists
    exact ⟨x n, fun i => hy i n t (by simpa [Nat.add_comm] using hn)⟩
  exact ⟨z, fun n t ht i => by rw [(p i).app_sub, hz i]; exact hy i n t ht⟩

theorem rightCont (hs : separates p) (he : exhaustive p B) (hB : ∀ i, (B i).RightCont) :
    (balls p B hs he).RightCont := by
  intro r
  apply le_antisymm
  · intro U x hx i
    simp only [Part.iInf_apply] at hx
    exact (hB i).mem fun s hs => hx s hs i
  · exact le_iInf fun s => le_iInf fun hr => (balls p B hs he).ball_mono hr.le

def gauge (B : ∀ i, Gauge (Y i)) (hs : separates p)
    (he : exhaustive p (fun i => (B i).toBalls)) (hc : closed p (fun i => (B i).toBalls)) :
    Gauge X where
  toBalls := balls p _ hs he
  complete := complete p _ hs he hc fun i => (B i).complete

def banach (B : ∀ i, Banach 𝕜 (Y i)) (hs : separates p)
    (he : exhaustive p (fun i => (B i).toBalls)) (hc : closed p (fun i => (B i).toBalls))
    (σ : 𝕜 → (X ⟶ X)) (hσ : ∀ a i, σ a ≫ p i = p i ≫ (B i).scalar a) : Banach 𝕜 X where
  toGauge := gauge p (fun i => (B i).toGauge) hs he hc
  rightCont := rightCont p _ hs he fun i => (B i).rightCont
  scalar := Scalars.ofJointlyMono (fun i => (B i).scalar) p
    (fun h => RAb.hom_ext _ _ fun x => hs _ _ fun i => congr_apply (h i) x)
    σ hσ
  scalar_ball a r := by
    intro U x hx i
    change (B i).ball _ (p i (σ a x))
    rw [← RAb.comp_apply, hσ]
    exact (B i).scalar_mem a (hx i)

theorem exhaustive_finite {ι : Type*} [Finite ι] {Y : ι → P.RAb}
    (p : ∀ i, X ⟶ Y i) (B : ∀ i, Balls (Y i)) : exhaustive p B := by
  classical
  let := Fintype.ofFinite ι
  intro U x
  have h (s : Finset ι) :
      Loc (fun f => ∃ r, ∀ i ∈ s, (B i).ball r (p i (X.res f x))) := by
    induction s using Finset.induction_on with
    | empty => exact Loc.pure fun _ => ⟨0, by simp⟩
    | @insert i s _ ih =>
      refine (((B i).loc (p i x)).and ih).mono ?_
      rintro V f ⟨⟨r, _, hr⟩, ⟨t, ht⟩⟩
      refine ⟨max r t, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [← (p j).natural]
        exact (B j).mono_mem (le_max_left ..) hr
      · exact (B j).mono_mem (le_max_right ..) (ht j hj)
  simpa using h Finset.univ

end Joint

section Pi

variable {ι : Type} {X : ι → P.RAb}

theorem sepPi : Joint.separates (proj X) := fun _ _ _ h => funext h

theorem closedPi (B : ∀ i, Balls (X i)) : Joint.closed (proj X) B :=
  fun _ x _ => ⟨x, fun _ => rfl⟩

variable [Finite ι]

def Balls.pi (B : ∀ i, Balls (X i)) : Balls (RAb.pi X) :=
  Joint.balls (proj X) B sepPi (Joint.exhaustive_finite ..)

def Gauge.pi (B : ∀ i, Gauge (X i)) : Gauge (RAb.pi X) :=
  Joint.gauge (proj X) B sepPi (Joint.exhaustive_finite ..) (closedPi _)

def Banach.pi (B : ∀ i, Banach 𝕜 (X i)) : Banach 𝕜 (RAb.pi X) :=
  Joint.banach (proj X) B sepPi (Joint.exhaustive_finite ..) (closedPi _)
    (fun a => piMap fun i => (B i).scalar a) (fun _ _ => rfl)

@[simp] theorem Balls.pi_ball (B : ∀ i, Balls (X i)) (r : ℝ) (x : RAb.pi X U) :
    (Balls.pi B).ball r x ↔ ∀ i, (B i).ball r (x i) := Iff.rfl
@[simp] theorem Gauge.pi_ball (B : ∀ i, Gauge (X i)) (r : ℝ) (x : RAb.pi X U) :
    (Gauge.pi B).ball r x ↔ ∀ i, (B i).ball r (x i) := Iff.rfl
@[simp] theorem Banach.pi_ball (B : ∀ i, Banach 𝕜 (X i)) (r : ℝ) (x : RAb.pi X U) :
    (Banach.pi B).ball r x ↔ ∀ i, (B i).ball r (x i) := Iff.rfl

@[simp] theorem Banach.pi_scalar (B : ∀ i, Banach 𝕜 (X i)) (a : 𝕜)
    (x : RAb.pi X U) (i : ι) : (Banach.pi B).scalar a x i = (B i).scalar a (x i) := rfl

end Pi

section Prod
variable {X Y : P.RAb}

def Balls.prod (B : Balls X) (C : Balls Y) : Balls (X.prod Y) where
  ball r := (B.ball r).preimage (fst X Y) ⊓ (C.ball r).preimage (snd X Y)
  ball_nonpos {r} hr := by
    apply bot_unique
    intro U x h
    simp [B.ball_nonpos hr, C.ball_nonpos hr] at h
    exact Prod.ext h.1 h.2
  neg_ball r := by
    ext U x
    simp
  add_ball hr hs := by
    rw [Part.add_le_iff]
    intro U x y hx hy
    exact ⟨B.add_mem hr hs hx.1 hy.1, C.add_mem hr hs hx.2 hy.2⟩
  sep := by
    apply bot_unique
    intro U x hx
    simp only [Part.iInf_apply] at hx
    exact Prod.ext (B.eq_zero fun r hr => (hx r hr).1) (C.eq_zero fun r hr => (hx r hr).2)
  exhaust := by
    apply top_unique
    intro U x _
    refine (Part.iSup_apply ..).mpr (((B.loc x.1).and (C.loc x.2)).mono ?_)
    rintro V f ⟨⟨r, _, hr⟩, ⟨s, _, hs⟩⟩
    exact ⟨max r s, B.mono_mem (le_max_left ..) hr, C.mono_mem (le_max_right ..) hs⟩

@[simp] theorem Balls.prod_ball (B : Balls X) (C : Balls Y) (r : ℝ) (x : X.prod Y U) :
    (B.prod C).ball r x ↔ B.ball r x.1 ∧ C.ball r x.2 := Iff.rfl

theorem Balls.RightCont.prod {B : Balls X} {C : Balls Y} (hB : B.RightCont) (hC : C.RightCont) :
    (B.prod C).RightCont := by
  intro r
  apply le_antisymm
  · intro U x hx
    simp only [Part.iInf_apply, Balls.prod_ball] at hx ⊢
    exact ⟨hB.mem fun s hs => (hx s hs).1, hC.mem fun s hs => (hx s hs).2⟩
  · exact le_iInf fun _ => le_iInf fun h => (B.prod C).ball_mono h.le

def Gauge.prod (B : Gauge X) (C : Gauge Y) : Gauge (X.prod Y) where
  toBalls := B.toBalls.prod C.toBalls
  complete := by
    intro U x r hr hm hb
    obtain ⟨y, hy⟩ := B.complete (fun n => (x n).1) r hr hm (fun n => (hb n).1)
    obtain ⟨z, hz⟩ := C.complete (fun n => (x n).2) r hr hm (fun n => (hb n).2)
    exact ⟨(y,z), fun n t h => ⟨hy n t h, hz n t h⟩⟩

@[simp] theorem Gauge.prod_ball (B : Gauge X) (C : Gauge Y) (r : ℝ) (x : X.prod Y U) :
    (B.prod C).ball r x ↔ B.ball r x.1 ∧ C.ball r x.2 := Iff.rfl

def Scalars.prod {R : Type*} [Ring R] (s : Scalars R X) (t : Scalars R Y) :
    Scalars R (X.prod Y) where
  toFun a := prodMap (s a) (t a)
  zero' := by rw [s.zero, t.zero]; rfl
  one' := by rw [s.one, t.one]; rfl
  add' a b := by rw [s.add, t.add]; rfl
  mul' a b := by rw [s.mul, t.mul]; rfl

def Banach.prod (B : Banach 𝕜 X) (C : Banach 𝕜 Y) : Banach 𝕜 (X.prod Y) where
  toGauge := B.toGauge.prod C.toGauge
  rightCont := B.rightCont.prod C.rightCont
  scalar := B.scalar.prod C.scalar
  scalar_ball a _ := fun {_ _} h => ⟨B.scalar_mem a h.1, C.scalar_mem a h.2⟩

@[simp] theorem Banach.prod_ball (B : Banach 𝕜 X) (C : Banach 𝕜 Y) (r : ℝ) (x : X.prod Y U) :
    (B.prod C).ball r x ↔ B.ball r x.1 ∧ C.ball r x.2 := Iff.rfl

@[simp] theorem Banach.prod_scalar (B : Banach 𝕜 X) (C : Banach 𝕜 Y)
    (a : 𝕜) (x : X.prod Y U) :
    (B.prod C).scalar a x = (B.scalar a x.1, C.scalar a x.2) := rfl

end Prod
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
