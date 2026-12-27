module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Desk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.Wind

/-!
# Long rides at fixed cost

For each sector we may take a different itinerary along a common
palette. Locally we use echo along the chosen itinerary; globally
we need the gauge law along the full palette.

Cost of the whole ride is governed by unitriangularity.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport

open Columns P2 P3
open scoped _root_.Matrix Pointwise
section Setup

variable (R : Realization) [R.World]

/-- Arch edge palettes and itineraries. -/
structure Ride (P : SectorRep) (t : Trial) where
  L : Lines
  n : ℕ
  note : L.Edge → Matrix P.ι P.ι (Notes R t)
  trail : PlaceOver arch → L.Trail n

variable {R} {P : SectorRep}

namespace Ride

variable (D : Height P.ι) {t : Trial} (r : Ride R P t)

/-- Local echo along the chosen itinerary. -/
@[expose] def Rings (c : ℝ) : Prop :=
  ∀ y s i j, Hush y (t.α c)
    (r.note ((r.trail y).edge s) i j - (if i = j then 1 else 0))

@[expose] def eye (m : ℕ) (z : PlaceOver arch) :
    Notes R t →+* Dots (Op (R.sWire t.x)) m :=
  (drip m).comp (LocallyConstant.evalRingHom z)

/-- Global wire correspondence. -/
@[expose] def Carries (c : ℝ) (B : Pole) : Prop :=
  ∀ (p : Nat.Primes) (a : ℕ), pp p a ∣ t.N →
    ∃ w : r.L.Edge → Matrix P.ι P.ι (Op (R.sWire t.x)),
      (∀ e, D.Unitri (w e)) ∧
      (∀ e i j, (w e i j).Admits (t.β c B (pp p a))) ∧
      ∀ z : PlaceOver arch, ∃ H : r.L.Vertex → Matrix P.ι P.ι (ZMod (p.val ^ a)),
        (∀ i, H r.L.start D.base i = if D.base = i then 1 else 0) ∧
        H r.L.finish = P.G p a (sector z) ∧
        ∀ e,
          (H (r.L.src e)).map (dye _ _) * (r.note e).map (eye (p.val^a) z) =
          (w e).map (drip (p.val^a)) * (H (r.L.tgt e)).map (dye _ _)

end Ride

structure Convoy (D : Height P.ι) (r : ∀ t, Ride R P t)
    (c : ℝ) (B : Pole) : Prop where
  unitri t e : D.Unitri ((r t).note e)
  rings t : (r t).Rings c
  carries t : (r t).Carries D c B
  light : Light c (fun t => {x | ∃ e i j, (r t).note e i j = x})
  few : Few (fun t => (r t).n)

end Setup

variable {R : Realization} [R.World] {P : SectorRep} {D : Height P.ι} {t : Trial}
  {c : ℝ} {B : Pole} {r : ∀ t, Ride R P t}

namespace Ride

private def run (r : Ride R P t) (y : PlaceOver arch) :=
  passing (fun s => r.note ((r.trail y).edge s))

private theorem hush_run {r : Ride R P t}
    (h : r.Rings c)
    (y : PlaceOver arch) (d : ℝ)
    (paid : ∀ s i j, Paid (t.α d) (r.run y s i j)) (s i j) :
    Hush y (t.α (d+c)) (r.run y s i j - (if i=j then 1 else 0)) := by
  induction s using Fin.induction with
  | zero =>
    rw [run, passing_zero, Matrix.one_apply, sub_self]
    exact .zero
  | succ s ih =>
    have step :
        r.run y s.succ - r.run y s.castSucc =
          r.run y s.castSucc * (r.note ((r.trail y).edge s) - 1) := by
      rw [mul_sub, mul_one, run, passing_succ]
    rw [← sub_add_sub_cancel _ (r.run y s.castSucc i j)]
    refine Hush.add ?_ ih
    rw [← Matrix.sub_apply, step, Matrix.mul_apply, Trial.α_add]
    apply Hush.sum
    intro k _
    rw [Matrix.sub_apply, Matrix.one_apply]
    exact Hush.mul_left (paid _ _ _) (h y s k j)

end Ride

namespace Convoy

private theorem harvest_light {f : Melody R}
    (h : Light c f) (hc : 0 ≤ c)
    (ι : Trial → Log.Shape) (few : Few (fun t => Fintype.card (ι t))) (d : ℕ) :
    Light (d • c) (fun t => harvest (ι t) (f t) d) := by
  induction d with
  | zero =>
    simp only [zero_smul, harvest]
    exact Light.one.insert_zero
  | succ d ih =>
    simp only [succ_nsmul, harvest]
    exact (Light.one.insert_zero.mono (add_nonneg (nsmul_nonneg hc d) hc)).add
      ((ih.mul h).insert_zero.sums ι few)

private theorem run_light (h : Convoy D r c B) (hc : 0 ≤ c) :
    Light (D.depth • c) (fun t => {x | ∃ y s i j, (r t).run y s i j = x}) := by
  let ι (t : Trial) := Log.Shape.of (Fin (r t).n × P.ι)
  have few : Few (fun t => Fintype.card (ι t)) :=
    (h.few.mul (.const (Fintype.card P.ι))).of_le fun t => by
      change Fintype.card (Fin _ × _) ≤ _
      rw [Fintype.card_prod, Fintype.card_fin]
  refine (harvest_light h.light hc ι few _).subset ?_
  rintro t _ ⟨y,s,i,j,rfl⟩
  refine passing_mem (fun a => (r t).note (((r t).trail y).edge a)) (fun _ => h.unitri _ _) ?_ s i j
  exact fun _ _ _ => ⟨_,_,_,rfl⟩

end Convoy

namespace Ride

private theorem harvest_admits {k : Pole} {I : Type} [Fintype I] (hk : 0 ≤ k) {d : ℕ}
    {x : Op (R.sWire t.x)}
    (hx : x ∈ harvest I {m | m.Admits k} d) :
    x.Admits (d • k) := by
  induction d generalizing x with
  | zero =>
    rw [zero_smul]
    rcases hx with rfl|hx
    · exact .zero
    rw [Set.mem_singleton_iff.mp hx]
    exact .one
  | succ d ih =>
    obtain ⟨u,hu,_,⟨v,hv,rfl⟩,rfl⟩ := hx
    refine .add ?_ (.sum ?_)
    · rcases hu with rfl|hu
      · exact .zero
      rw [Set.mem_singleton_iff.mp hu]
      exact .mono .one (nsmul_nonneg hk _)
    · intro i _
      rcases hv i with h | ⟨x,hx,y,hy,h⟩
      · rw [h]; exact .zero
      rw [← h, succ_nsmul]
      exact (ih hx).mul hy

private theorem beta_nsmul (d : ℕ) (m) :
    t.β (d • c) (d • B) m = d • t.β c B m := by
  induction d with
  | zero => simp
  | succ d ih => rw [succ_nsmul, succ_nsmul, Trial.β_add, ih, succ_nsmul]

private theorem carries_files {r : Ride R P t}
    (h : r.Carries D c B) (hc : 0 ≤ c) (hB : 0 ≤ B)
    (y : PlaceOver arch) (p : Nat.Primes) (a : ℕ) (ha : pp p a ∣ t.N) :
    Files (t.β (D.depth • c) (D.depth • B) (pp p a)) (p.val ^ a) (P.G p a)
      (r.run y (Fin.last r.n) D.base) := by
  obtain ⟨w,uw,pw,hw⟩ := h p a ha
  let wf := passing (fun s => w ((r.trail y).edge s))
  refine ⟨wf (Fin.last r.n) D.base, fun i => ?_, fun z => ?_⟩
  · rw [beta_nsmul]
    apply harvest_admits (I := Fin r.n × P.ι) (t.β_nonneg hc hB _)
    exact passing_mem _ (fun _ => uw _) (fun _ i j => pw _ i j) _ _ _
  obtain ⟨H, start, finish, law⟩ := hw z
  let ψ := dye (Op (R.sWire t.x)) (p.val^a)
  have all (s) :
      (H r.L.start).map ψ * (r.run y s).map (eye _ z) =
      (wf s).map (drip _) * (H ((r.trail y).along s)).map ψ := by
    induction s using Fin.induction with
    | zero =>
      simp only [run,wf,passing_zero, Matrix.map_one _ (map_zero _) (map_one _), one_mul, mul_one,
        Lines.Trail.start]
    | succ s ih =>
      unfold run wf at ih ⊢
      rw [passing_succ, passing_succ, Matrix.map_mul, Matrix.map_mul, ← mul_assoc, ih,
        ← (r.trail y).src, mul_assoc, mul_assoc, law, (r.trail y).tgt]
  specialize all (Fin.last r.n)
  rw [(r.trail y).finish, finish] at all
  funext i
  refine Eq.trans ?_ (Matrix.ext_iff.mpr all D.base i)
  simp [Matrix.mul_apply,start,apply_ite ψ]; rfl

end Ride

theorem Convoy.fly (h : Convoy D r c B) (hc : 0 ≤ c) (hB : 0 ≤ B) :
    Fly R P (Pi.single D.base 1) (Set.range (Pi.single D.base)) := by
  have le : D.depth • c ≤ D.depth • c + c := le_add_of_nonneg_right hc
  refine ⟨_, (nsmul_nonneg hc _).trans le, _, nsmul_nonneg hB D.depth,
    fun t y => (r t).run y (Fin.last (r t).n) D.base, ?_, ?_, ?_, ?_⟩
  · apply ((h.run_light hc).mono le).subset
    rintro t _ ⟨y,i,rfl⟩
    exact ⟨y,_,_,i,rfl⟩
  · intro t y i
    simp only [Pi.single_apply, eq_comm (a:=i), apply_ite (Int.cast : ℤ → Notes R t), Int.cast_one, Int.cast_zero]
    exact (r t).hush_run (h.rings t) y _
      (fun s i j => (h.run_light hc).paid ⟨y,s,i,j,rfl⟩) _ _ _
  · rintro t y _ ⟨x,rfl⟩
    have tri : D.Unitri ((r t).run y (Fin.last (r t).n)) :=
      passing_unitri _ (fun _ => h.unitri _ _) _
    simp [dotProduct,Pi.single_apply,tri.diag]
  · intro t y p a ha
    exact ((r t).carries_files (h.carries t) hc hB y p a ha).mono (t.β_mono le le_rfl _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport
