module

public import OAI.NumberTheory.Langlands.BlochKato.Boiler.Monk
public import OAI.NumberTheory.Langlands.BlochKato.Boiler.Echo
public import OAI.NumberTheory.Langlands.BlochKato.Cart.Free
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.PotScene
import OAI.NumberTheory.Langlands.Mark.Exists
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Favoring independent sums

Sweeping enables the midpoint argument between independent
factors, even with a third spectator factor present.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Boiler

open EN Lab Section Fam ArithmeticIntersections.Packet Mark

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

section Sweep

variable [Scene F] {a b : ℝ} {x y : Score2 F.Generic}

lemma Shallow.plus (h : Shallow F x a) (k : Shallow F y b)
    (apart : Apart x y) (e : F.SweepFacts) : Shallow F (x+y) (√(a^2+b^2)) :=
  fun i => (e.tensor apart (fun j => ⟨_,h j⟩) (fun j => ⟨_,k j⟩) i).2 (h i) (k i)

lemma Shallow.val (h : Shallow F x a) (k : Shallow F y b)
    (apart : Apart x y) (e : F.SweepFacts) (i) :
    (F.free.pot i) (x+y) = F.free.pot i x + F.free.pot i y :=
  (e.tensor apart (fun j => ⟨_,h j⟩) (fun j => ⟨_,k j⟩) i).1

lemma Concord.spectator (h : Concord F x y b) {z} (k : Shallow F z a)
    (ax : Apart z x) (ay : Apart z y) (am : Apart z (half x y))
    (em : half (z+x) (z+y) = z + half x y)
    (e : F.SweepFacts) : Concord F (z+x) (z+y) (√(a^2+b^2)) := by

  intro i
  refine ⟨(k.plus h.left ax e i).mem, (k.plus h.symm.left ay e i).mem, ?_, ?_⟩
  · rw [em, k.val h.left ax e, k.val h.symm.left ay e, k.val h.center am e]
    linarith only [(h i).iden]
  · rw [em]; exact k.plus h.center am e i

variable [F.Sound] [Fam.RRAPI] [Degree.GridAPI.{0}] [Degree.EnergyAPI.{0}]

lemma Shallow.concord (h : Shallow F x a) (k : Shallow F y b)
    (apart : Apart x y) (e : F.SweepFacts) :
    Concord F x y (√(a^2+b^2)) := by
  intro i
  refine ⟨(h i).mem, (k i).mem, ?_, ?_⟩
  · rw [half_eq, ← Score2.dilate_eq, F.free.pot_dilate _ _ (by norm_num), h.val k apart e]
    ring
  · rw [half_eq, ← Score2.dilate_eq]
    exact (h.plus k apart e).dilate _ _

theorem Favor.plus [Fam.AxisAPI] {w} (fav : Favor F w)
    (h : Shallow F x a) (k : Shallow F y b) (apart : Apart x y) (e : F.SweepFacts) :
    w x + w y ≤ w (x+y) := by
  have hm := fav.half_le (h.concord k apart e)
  obtain ⟨d,r,_⟩ := fav
  rw [half_eq, ← Score2.dilate_eq, (h.plus k apart e).homogeneous r (by norm_num),
    smul_eq_mul] at hm
  linarith only [hm]

end Sweep

variable [Scene F] [Gates F] {C : Cart F} {A U : Lab finiteKit}

variable [Cart.FreeAPI]
  {x : State C.X A} {y : State C.X U} {a b : ℝ}

lemma still_draw (v : C.Valid) (p : Place A) :
    Still C.free x a ↔ Shallow F (C.draw p x) a := by
  refine ⟨fun h i => (v.free.exactOn i p).slopeLe.mp ?_,
    fun h => ⟨(v.free.exactOn false p).slopeLe.mpr (h false),
      (v.free.exactOn true p).slopeLe.mpr (h true)⟩⟩
  cases i
  · exact h.1
  · exact h.2

variable [SweepAPI] [StabilizeAPI]

omit [Cart.FreeAPI] in
lemma apart_draw (v : C.Valid) {p : Place A} {q : Place U}
    (d : Disjoint p.wires q.wires) :
    Apart (C.draw p x) (C.draw q y) :=
  ⟨_, _, Local.of_finite p.finite, Local.of_finite q.finite,
    (v.draw_on p x).2.1, (v.draw_on q y).2.1, d⟩

variable [Fam.RRAPI] [Degree.GridAPI.{0}] [Degree.EnergyAPI.{0}]

theorem sharp (v : C.Valid) : Sharp C.free where
  law := v.free.law
  pair {A U x y a b} hx hy := by
    obtain ⟨p⟩ : Nonempty (Place A) := inferInstance
    obtain ⟨q,d⟩ := Place.exists_disjoint U (Local.of_finite p.finite)
    rw [still_draw v (p.prod q d.symm), v.draw_tens]
    exact ((still_draw v p).mp hx).plus ((still_draw v q).mp hy) (apart_draw v d.symm) v.sweep
  scale {A x a} hx t := by
    have := v.sound
    obtain ⟨p⟩ : Nonempty (Place A) := inferInstance
    rw [still_draw v p, v.draw_dilate]
    exact ((still_draw v p).mp hx).dilate t

variable [Fam.AxisAPI]

theorem echo (v : C.Valid)
    {f : {A : Lab finiteKit} → State C.X A → ℝ} {w}
    (fav : Favor F w)
    (read : ∀ {A : Lab finiteKit} {x : State C.X A} {a},
      Still C.free x a → ∀ p, f x = w (C.draw p x)) :
    Echo C.free f := by
  have := v.sound
  have := v.cone
  have sp := sharp v
  constructor
  · intro A U x a hx e
    obtain ⟨p⟩ : Nonempty (Place U) := inferInstance
    have he := v.draw_push p e x
    rw [read hx (p.trans e.toEquiv.symm), ← he]
    exact read ((still_draw v p).mpr (by rw [he]; exact (still_draw v _).mp hx)) p
  · intro A x a hx U
    obtain ⟨p⟩ : Nonempty (Place A) := inferInstance
    obtain ⟨q,d⟩ := Place.exists_disjoint U (Local.of_finite p.finite)
    rw [read (sp.pair hx (still_zero sp.law U)) (p.prod q d.symm), read hx p,
      v.draw_tens, v.draw_zero, add_zero]
  · intro A U x y a b hx hy
    obtain ⟨p⟩ : Nonempty (Place A) := inferInstance
    obtain ⟨q,d⟩ := Place.exists_disjoint U (Local.of_finite p.finite)
    rw [read (sp.pair hx hy) (p.prod q d.symm), read hx p, read hy q, v.draw_tens]
    exact fav.plus ((still_draw v p).mp hx) ((still_draw v q).mp hy)
      (apart_draw v d.symm) v.sweep
  · intro A U x y a b hx hy
    obtain ⟨q⟩ : Nonempty (Place U) := inferInstance
    obtain ⟨r,d⟩ := Place.exists_disjoint U (Local.of_finite q.finite)
    let qr : Place (U.prod U) := q.prod r d.symm
    obtain ⟨p,z⟩ := Place.exists_disjoint A (Local.of_finite qr.finite)
    have dq : Disjoint p.wires q.wires := z.mono_right Set.subset_union_left
    have dr : Disjoint p.wires r.wires := z.mono_right Set.subset_union_right
    have tx := (still_draw v p).mp hx
    have con := ((still_draw v q).mp hy).concord ((still_draw v r).mp hy)
      (apart_draw v d.symm) v.sweep
    have mid : half (C.draw q y) (C.draw r y) = C.draw qr (soft y) := by
      rw [half_eq, soft, v.draw_dilate, show qr = q.prod r d.symm from rfl, v.draw_tens,
        Score2.dilate_eq]
    have shift (l m : State C.X (U.prod U)) :
        half (C.draw p x + C.draw qr l) (C.draw p x + C.draw qr m) =
          C.draw p x + half (C.draw qr l) (C.draw qr m) := by
      unfold half
      rw [← v.draw_tens _ _ z, ← v.draw_tens _ _ z, ← v.draw_interp,
        interp_tens, interp_self, ← v.draw_interp]
      exact v.draw_tens ..
    specialize shift (y ⊗ₑ 0) (0 ⊗ₑ y)
    rw [show qr = q.prod r d.symm from rfl, v.draw_tens, v.draw_tens, v.draw_zero, v.draw_zero,
      zero_add, add_zero] at shift

    have m := fav.half_le (con.spectator tx (apart_draw v dq) (apart_draw v dr)
      (by rw [mid]; exact apart_draw v z) shift v.sweep)
    have s : Still C.free (soft y) _ := sp.scale (sp.double hy) (1/2)
    rw [shift, mid, ← v.draw_tens _ _ dq, ← v.draw_tens _ _ dr,
      ← v.draw_tens _ _ z, ← read (sp.pair hx hy), ← read (sp.pair hx hy),
      ← read (sp.pair hx s)] at m
    linarith only [m]

end OAI.NumberTheory.Langlands.BlochKato.Boiler
