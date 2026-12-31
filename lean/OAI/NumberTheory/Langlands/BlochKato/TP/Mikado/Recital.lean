module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Notes
public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Digit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Evaluation

/-!
# Integral evaluation into exam towers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Mikado

open CMP Tower Notes

variable {R : Type} [Ring R] {W : Nominal R}
variable {p : ℕ} [Fact p.Prime] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {S : Finset (Place ℚ)}

structure Fits (s : Arcs p ι κ) (I : Ink p ι κ) (v : ↥S) : Prop where
  rep (g) : I.ρ g = s.ρ g
  lens (n) (u : ↥S) (σ) :
    slit v (I.l n) u 1 (u.val.loc.galMap σ)⁻¹ = digits.mat n (s.δ u σ)

structure School (B : Album W) (s : Arcs p ι κ) (I : Ink p ι κ)
    (v : ↥S) (h : ℝ) (J : Finset ℕ) : Prop where
  operates : B.Operates
  sky : B.Sky
  scene : Scene S h
  good : I.Good S v
  fits : Fits s I v
  places : 2 ≤ S.card
  axes : J.Nonempty

namespace School
variable {B : Album W} {s : Arcs p ι κ} {I : Ink p ι κ} {v : ↥S} {h : ℝ} {J : Finset ℕ}
  (r : School B s I v h J)

abbrev amps := r.operates.exact.seqTower p Unit
abbrev papers := r.operates.examTower r.scene v r.good J

variable (n : ℕ)
include r

lemma room : Classroom B h (I.a n) v (I.l n) :=
  ⟨r.operates, r.sky, r.scene, r.good.a n, r.good.l n⟩

lemma wrep (g t x) :
    W.map (I.a n g) (vec W n t x) = vec W n (Matrix.mulVec (s.ρ g) t) x := by
  rw [vec_mat n r.operates.exact, Ink.a, r.fits.rep]

lemma triple (b : lattice s v) (x) :
    WTriple W (I.a n) v (I.l n) (vec W n (T s v b) x)
      (fun g => vec W n (C s v g b) x)
      (fun u => vec W n (Y s v u b) x) where
  lc := ((lc_vec W n).comp_continuous (continuous_C b)).comp (fun f => f x)
  viaGS g k e := by rw [viaGS b g k e]
  cocycle g k := by
    rw [cocycle, vec_add n r.operates.exact, LinearMap.add_apply, r.wrep, add_comm]
  base := by rw [base, vec_zero n r.operates.exact]; rfl
  primitive u σ := by
    rw [primitive, vec_add n r.operates.exact, vec_sub n r.operates.exact,
      r.wrep, r.fits.lens, ← vec_mat n r.operates.exact]
    rfl

def play (b : lattice s v) : r.amps.X n →ₗ[R] r.papers.X n :=
  (r.room n).eval J (vec W n (T s v b))
    (fun g => vec W n (C s v g b)) (fun u => vec W n (Y s v u b)) (r.triple n b)

lemma displays (b : lattice s v) (x) :
    Displays B (I.a n) v (I.l n) (r.play n b x).val (vec W n (T s v b) x)
      (fun g => vec W n (C s v g b) x)
      (fun u => vec W n (Y s v u b) x) :=
  (r.room n).displays_eval J _ _ _ (r.triple n b) x

lemma play_add (b d : lattice s v) :
    r.play n (b+d) = r.play n b + r.play n d := by
  refine LinearMap.ext fun x => Subtype.ext ((r.displays n (b+d) x).unique r.operates.toBasic ?_)
  simp only [map_add, vec_add n r.operates.exact, LinearMap.add_apply]
  exact (r.displays n _ x).add (r.displays n _ x)

abbrev op := action (p := p) n r.operates.exact

lemma play_scale (a : ℤ_[p]) (b : lattice s v) (x) :
    r.play n (scale a b) x = r.play n b (r.op n a x) := by
  refine Subtype.ext ((r.displays n (scale a b) x).unique r.operates.toBasic ?_)
  simp only [scale_T, scale_C, scale_Y, vec_smul n r.operates.exact]
  exact r.displays ..

variable {n}

lemma down_play {m} (h : m ≤ n) (b : lattice s v) (x) :
    r.papers.down h (r.play n b x) = r.play m b (r.amps.down h x) := by
  have d := (r.displays n b x).map r.operates.toBasic r.operates.exact (I.a_maps h) (I.l_maps h)
  simp only [down_vec r.operates.exact] at d
  exact Subtype.ext (d.unique r.operates.toBasic (r.displays ..))

def recite (b : lattice s v) : r.amps ⟶t r.papers where
  f n := r.play n b
  down_f h := r.down_play h b

variable {D : Type} [Fintype D]

lemma vanish (b : D → lattice s v) (x : D → r.amps.X n)
    (h : (∑ i, r.play n (b i) (x i)) = 0) :
    (∑ i, vec W n (T s v (b i)) (x i)) = 0 ∧
    (∀ g, (∑ i, vec W n (C s v g (b i)) (x i)) = 0) ∧
    (∀ u, (∑ i, vec W n (Y s v u (b i)) (x i)) = 0) := by
  have d := Displays.sum (fun i => r.displays n (b i) (x i)) Finset.univ
  have e := congrArg Subtype.val h
  change ((r.operates.graded r.scene v r.good J).incl.f n) _ = 0 at e
  rw [map_sum] at e
  obtain ⟨t,c,y⟩ := d.vanish r.operates r.sky (r.good.a n).toAction r.axes e
  exact ⟨t, fun g => by simpa only [Finset.sum_apply, Pi.zero_apply] using congrFun c g,
    fun u => by simpa only [Finset.sum_apply, Pi.zero_apply] using congrFun y u⟩

def Legible (f : lattice s v → ℤ_[p]) :=
  ∀ (n : ℕ) (D : Type) [Fintype D] (b : D → lattice s v) (x : D → r.amps.X n),
    (∑ i, r.play n (b i) (x i)) = 0 → (∑ i, r.op n (f (b i)) (x i)) = 0

private lemma pick {K : Type} [Fintype K] (t : D → K → ℤ_[p]) (x : D → r.amps.X n)
    (h : (∑ i, vec W n (t i) (x i)) = 0) (k : K) :
    (∑ i, r.op n (t i k) (x i)) = 0 := by
  have e := congrArg (W.map (firstPick n k)) h
  simp only [map_sum, map_zero, vec_pick n r.operates.exact] at e
  exact e

lemma legible_T (i : κ) : r.Legible (fun b => T s v b i) :=
  fun _ _ _ b x h => r.pick (fun k => T s v (b k)) x (r.vanish b x h).1 i

lemma legible_C (g) (i : ι) : r.Legible (fun b => C s v g b i) :=
  fun _ _ _ b x h => r.pick (fun k => C s v g (b k)) x ((r.vanish b x h).2.1 g) i

lemma legible_Y (u) (i : ι) : r.Legible (fun b => Y s v u b i) :=
  fun _ _ _ b x h => r.pick (fun k => Y s v u (b k)) x ((r.vanish b x h).2.2 u) i

end School
end OAI.NumberTheory.Langlands.BlochKato.TP.Mikado
