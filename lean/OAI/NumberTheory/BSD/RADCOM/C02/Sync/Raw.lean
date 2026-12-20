module
public import OAI.NumberTheory.BSD.RADCOM.C02.Sync.Anchor
public import OAI.NumberTheory.BSD.RADCOM.C02.Repertoire

/-!
# Synchronizing model maps and packets
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.Sync

open OAI.NumberTheory.HeckeWeil AR G Filter
open scoped Topology

open Ent Witt Tape

variable {F : Frame} [Copies F] {S : Signals F}
variable {K : NF} {M : WeightPlan} {A : Finset Nat.Primes} {C : ℝ}
variable {ν : Local K A → ℝ} {R : Rhythm ν} {r : R.Beat → Room S}

namespace Passage
variable {σ : Type*} {U : σ → Web F} [∀ i, Lat (U i)] [∀ i, Blocks (U i)]
variable {W : Web F} [Lat W] [Blocks W]

private lemma maps {l : Nat.Primes} (p : Passage U W (fun _ => 1)) (full : p.Full)
    {r : Recode (frame M.scale) F}
    {c : ∀ i D, ℝ → U i (r D)} {z : ∀ D, ℝ → W (r D)}
    (zero : ∀ i D, c i D 0 = 0)
    (rel : ∀ D {t}, 0 ≤ t → p.Rel (fun i => c i D t) (z D t))
    (m : ∀ i, ModelMaps l r (c i)) :
    ∃ final : ModelMaps l r z, ∀ {D} (x : Digit.Pos D),
      p.Rel (fun i => (m i).send x) (final.send x) := by
  have exists_pt (D : Digit l M) (x : D.Pos) : ∃ a, p.Rel (fun i => (m i).send x) a := by
    let y := PosLat.shift (⊥ : D.Pos) 0
    refine full _ ⟨Real.sqrt (PosLat.d2 x y), fun i => ?_⟩
    have t : (m i).send y = 0 := ((m i).scalar D le_rfl).trans (zero i _)
    rw [← (m i).dist_send x y, t, Real.sqrt_sq dist_nonneg]; exact le_rfl
  choose send hx using exists_pt
  let final : ModelMaps l r z := {
    send := send _
    dist_send := fun x y => ((hx _ x).dist_one (hx _ y)).eq (p.const _)
      (.of_forall fun i => (m i).dist_send x y)
    center := fun x => (hx _ x).center (.of_forall fun i => (m i).center x)
    prod := fun x y => (hx _ (x.prod y)).eq (((hx _ x).ten (hx _ y)).act _)
      (.of_forall fun i => (m i).prod x y)
    pull := fun D _ g y => ((hx _ (Digit.Pos.pull D g.hom y)).act _).eq (hx _ y)
      (.of_forall fun i => (m i).pull D g y)
    scalar := fun D _ ht => (hx _ _).eq (rel _ ht)
      (.of_forall fun i => (m i).scalar D ht)
  }
  exact ⟨final, hx _⟩

private lemma meets {p : Passage U W (fun _ => 1)}
    {r : Recode (frame M.scale) F} {c : ∀ i D, ℝ → U i (r D)} {z : ∀ D, ℝ → W (r D)}
    {q : Request K M} {N : Modulus} {v : Local K A}
    {m : ∀ i, ModelMaps v.val.1 r (c i)} {final : ModelMaps v.val.1 r z}
    {x : ∀ i, ℝ → U i (r (q.reg N))} {y : ℝ → W (r (q.reg N))}
    (rel : ∀ {D} (a : Digit.Pos D), p.Rel (fun i => (m i).send a) (final.send a))
    (ex : ∀ {s}, 0 ≤ s → p.Rel (fun i => x i s) (y s))
    (data : ∀ i, Meets q N v (m i) (x i)) :
    Meets q N v final y where
  emits_zero ht := (ex ht.le).emits p.zero (fun i => (data i).emits_zero ht)
  emits_box {t b} ht hb :=
    (ex ht.le).emits (f := digit q.K q.d N v.val.1 b)
      (rel (box (v.val.2.comp q.σ) q.d b q.B t)) (fun i => (data i).emits_box ht hb)

end Passage

namespace Console

variable [Nonempty (Local K A)]

lemma raw (c : Console r) (b : Buoy M.scale S) (h : ∀ i, b.Holds (R.zoom r i))
    (rep : Repertoire K M A C b Rhythm.Beat.v (R.zoom r)) :
    Raw K M C A id (c.anchored b h) := by
  obtain ⟨m, req⟩ := rep
  have maps (v : Local K A) : ∃ final : ModelMaps v.val.1 b.r (b.atRoom (c.localRoom v)),
      ∀ {D} (x : Digit.Pos D), (c.wire v).p.Rel
        (fun a => (m ((c.wire v).beat a)).send x) (final.send x) :=
    (c.wire v).p.maps (l := v.val.1) (c.wire v).full (fun _ => (h _).zero)
      (fun _ _ ht => (c.wire v).rel _ ht)
      (fun a => m ((c.wire v).beat a))
  choose model rel using maps
  refine ⟨model, fun q t => ?_⟩
  obtain ⟨N, w, x, cost, data⟩ := req q t
  have ex (v : Local K A) {s : ℝ} (hs : 0 ≤ s) :
      (c.wire v).p.Rel
        (fun a => (R.zoom r ((c.wire v).beat a)).play x s)
        ((c.g.d v).R (dil s (c.g.v x))) := by
    rw [(c.g.d v).R_var _ hs]
    exact (c.wire v).rel _ hs
  inhabit Local K A
  have one := ex default zero_le_one
  rw [dil_one] at one
  refine ⟨N, w, c.g.v x, ?_, ?_, (c.g.bound x).trans (WithTop.coe_le_coe.mpr cost), fun v => ?_⟩
  · exact ((c.g.d default).center _).mpr (one.center (.of_forall fun _ => (data _).1))
  · change size (c.g.v x) ^ 2 ≤ _
    rw [← (c.g.d default).solar.size]
    exact one.size_one.le ((c.wire default).p.const _) (.of_forall fun _ => (data _).2.1)
  · change Meets q N v (model v) (fun t => (c.g.d v).R (dil t (c.g.v x)))
    exact Passage.meets (v := v) (m := fun a => m ((c.wire v).beat a))
      (x := fun a => (R.zoom r ((c.wire v).beat a)).play x)
      (rel v) (ex v) (fun a => (data ((c.wire v).beat a)).2.2)

end Console
end OAI.NumberTheory.BSD.RADCOM.C02.Sync
