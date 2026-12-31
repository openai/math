module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Optic
public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Columns.Clearing
public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Recital
public import OAI.NumberTheory.Langlands.BlochKato.TP.Bearing

/-!
# The arithmetic comparison after zoom

At p-density, the finite-level display presentation induces a
canonical amplification of the normalized triple space to
the scanned exam. This comparison is onto in the full-rate case.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Mikado

namespace School

open CMP Tower Notes Resonance Filter
open scoped ENNReal Topology

variable {E : Point} {Ω : Type} {U : Ultrafilter Ω} {α : Ω → ℝ≥0∞} {μ : Ω → Cardinal.{0}}
variable {p : ℕ} [Fact p.Prime] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {S : Finset (Place ℚ)} {W : Nominal E.R}
  {B : Album W} {s : Arcs p ι κ} {I : Ink p ι κ} {v : ↥S} {h : ℝ} {J : Finset ℕ}
  (r : School B s I v h J)

structure Small : Prop where
  amps : r.amps.Thin p
  slope : r.amps.slope p = 1
  papers : r.papers.Thin p

lemma small {b} (chk : B.Checked b) (card : 4 ≤ J.card) : r.Small := by
  have hp : 0 < Real.log p := Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have len : E.length (r.amps.X 1) = ENNReal.ofReal (Real.log p) :=
    (chk.scale.length _).trans (by rw [logCard, digits.card]; simp)
  have hf := r.operates.exact.seqTower_flat p Unit
  have ht : r.amps.Thin p := ⟨hf.1, fun _ => chk.scale.stone _, len ▸ ENNReal.ofReal_ne_top⟩
  exact ⟨ht, by rw [ht.slope_of_epi hf.2, len, ENNReal.toReal_ofReal hp.le, div_self hp.ne'],
    r.operates.examTower_budget .., fun _ => chk.exam_stone ..,
    chk.exam_finite r.scene (r.good.a _) (r.good.l _) card⟩

lemma Small.rate (m : r.Small) : r.papers.slope p = B.rate S h v I J := by
  have t : Tendsto (B.avg S h v I J) atTop (𝓝 (r.papers.slope p)) := m.papers.tendsto_slope
  exact t.limUnder_eq.symm

variable (P : Point.Transfer (fun _ => E) U α μ) (k : Ω → ℕ)

abbrev Song :=
  Columns P.target.R ℚ_[p] (Notes s v) (scan P k r.amps) (scan P k r.papers)

/-- The defining property: on the integral lattice, evaluation is
given by actual finite-level play, and scalar multiplication on
amplifiers comes from the digit modules. -/
structure Sings (c : r.Song P k) : Prop where
  act (a : ℤ_[p]) : c.act (unit p a) = P.lin (fun i => r.op (k i) a)
  integer (b : lattice s v) : c.e b.val = P.lin (fun i => r.play (k i) b)

private def act : ℤ_[p] →+* Module.End P.target.R (scan P k r.amps) where
  toFun a := P.lin (fun i => r.op (k i) a)
  map_zero' := by simp only [map_zero]; exact lin_zero P
  map_one' := by simp only [map_one]; exact lin_id P
  map_add' _ _ := by simp only [map_add]; exact lin_add ..
  map_mul' _ _ := by simp only [map_mul]; exact lin_comp ..

private def tune :
    lattice s v →+ (scan P k r.amps →ₗ[P.target.R] scan P k r.papers) :=
  AddMonoidHom.mk' (fun b => P.lin (fun i => r.play (k i) b))
    (by intro a b; simp only [r.play_add, lin_add])

variable {r P k} (m : r.Small) (d : Optic p P k) {z : r.Song P k}
include m d

theorem Sings.unique (hz : r.Sings P k z) {z'} (hz' : r.Sings P k z') : z = z' :=
  Columns.unique Notes.dense (d.free m.amps) (d.free m.papers) _ _
    (fun _ => (hz.act _).trans (hz'.act _).symm)
    (fun _ => (hz.integer _).trans (hz'.integer _).symm)

theorem exists_song : ∃ z, r.Sings P k z := by
  refine (Columns.lift (act := r.act P k) Notes.dense Subtype.val_injective
    (d.free m.amps) (d.free m.papers) (r.tune P k) ?_).imp (fun _ h => ⟨h.1,h.2⟩)
  intro a b
  refine ⟨scale a b, rfl, DFunLike.congr_fun (show r.tune P k (scale a b) =
    r.tune P k b ∘ₗ r.act P k a from ?_)⟩
  have g i : r.play (k i) (scale a b) = r.play (k i) b ∘ₗ r.op (k i) a :=
    LinearMap.ext (r.play_scale (k i) a b)
  change P.lin _ = _
  rw [funext g, lin_comp]
  rfl

private lemma reader (hz : r.Sings P k z) (ℓ : Module.Dual ℚ_[p] (Notes s v))
    {f : lattice s v → ℤ_[p]} (hf : r.Legible f) (e : ∀ b, ℓ b.val = unit p (f b)) :
    ℓ ∈ z.readers := by
  refine z.reader Notes.dense (d.free m.amps) ℓ ?_
  intro D _ b x
  change (∑ j, z.e (b j).val (x j)) = 0 → (∑ j, z.act (ℓ (b j).val) (x j)) = 0
  simp only [hz.integer, e, hz.act]
  exact read_transfer P _ _ (fun i => hf (k i) D b) x

theorem Sings.readers_top [FiniteDimensional ℚ_[p] (Notes s v)] (hz : r.Sings P k z) :
    z.readers = ⊤ := by
  refine z.readers_top (fun x hx => Notes.vanish x (funext fun i => ?_)
    (fun g => funext fun i => ?_) (fun u => funext fun i => ?_))
  · exact hx (LinearMap.proj i ∘ₗ Notes.t s v)
      (reader m d hz _ (r.legible_T i) (fun _ => rfl))
  · exact hx (LinearMap.proj i ∘ₗ Notes.c s v g)
      (reader m d hz _ (r.legible_C g i) (fun _ => rfl))
  · exact hx (LinearMap.proj i ∘ₗ Notes.y s v u)
      (reader m d hz _ (r.legible_Y u i) (fun _ => rfl))

lemma Small.length_amps : P.target.length (scan P k r.amps) = 1 := by
  rw [d.length m.amps, m.slope, ENNReal.ofReal_one]

lemma Small.length_papers :
    P.target.length (scan P k r.papers) = ENNReal.ofReal (B.rate S h v I J) := by
  rw [d.length m.papers, m.rate]

theorem Sings.full [FiniteDimensional ℚ_[p] (Notes s v)] (hz : r.Sings P k z)
    (rate : B.rate S h v I J = Module.finrank ℚ_[p] (Notes s v)) : z.Full :=
  z.full_of_readers (d.stone m.amps) (m.length_amps d)
    (by rw [m.length_papers d, rate, ENNReal.ofReal_natCast]) (d.stone m.papers)
    (hz.readers_top m d)

end School
end OAI.NumberTheory.Langlands.BlochKato.TP.Mikado
