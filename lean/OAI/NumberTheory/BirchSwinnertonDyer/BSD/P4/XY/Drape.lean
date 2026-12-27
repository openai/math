module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ward
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Lift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Curtains.Curtains
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Drape.Pattern
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Drape.Stitch


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY

open Hol Y P2 P5.Lie Bead Curtains
variable {C : Context}

@[expose] public def launch (B : Bead C)
    {V : Log.Shape} {P : Plan V} {F : Finset (Place ℚ)} {n : ℕ}
    (c : P.Column (t n)) (h : Funded n F c.B) (v : V) : B.Blend :=
  ∑ σ,
    let e := (h.torch B).pair σ
    long (c.views σ) e v * e.last

variable {B : Bead C}

@[expose] public def Drape (r : B.Rail 1) {I : Type} (n : I → ℕ) : Prop :=
  ∀ {V : Log.Shape} {R : V → ℂ} {K F} {G : I → Sec (Matrix V V ℤ)} {P : Plan V}
    (c : ∀ i, P.Column (t (n i))) (h : ∀ i, (c i).Frames K R F (G i)),
    let X i := launch B (c i) (h i).fee
    ∃ Y : I → letter.obj.ι → B.Blend,
      Lift r n 10 Y ∧
      (∀ v, (C.R.lie dyad).Cheap n (fun i => am (r.slip 0 10 (g (n i)) (X i v)))) ∧
      (∀ l, (C.R.lie dyad).Cheap n (fun i =>
        (scale (n i))⁻¹ • am (r.slip 0 10 (t (n i)) (Y i l)))) ∧
      (∀ l, (C.R.lie dyad).Ultra n (fun i =>
        (∑ v, period.symm (R v) l • am (r.slip 0 10 (d (n i)) (X i v))) -
        (scale (n i))⁻¹ • am (r.slip 0 10 (d (n i)) (Y i l))))

namespace Drape

open Spine _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable (r : B.Rail 1)
  {I : Type} {n : I → ℕ} {V : Log.Shape} {R : V → ℂ} {P : Plan V}
  {K : ℕ} {F : Finset (Place ℚ)} {G : I → Sec (Matrix V V ℤ)}
  (c : ∀ i, P.Column (t (n i))) (h : ∀ i, (c i).Frames K R F (G i))

def pair (σ : Bool) (i) : Dyad B.steadyRing (c i).B σ :=
  ((h i).fee.torch B).pair σ

def play (σ : Bool) (i : I) (v : V) : B.Blend :=
  short ((c i).views σ) (pair (B := B) c h σ i) v * (pair (B := B) c h σ i).last

def total (i : I) (v : V) : B.Blend := ∑ σ, play (B := B) c h σ i v

include h in
lemma fine (σ i) : Fine ((c i).views σ) K R := fun γ => ⟨_,_,(h i).good σ γ⟩

lemma chill (σ) : (r.spine dyad).Chill (n := t ∘ n)
    (fun i => (c i).cloud σ) (pair c h σ) :=
  r.chill dyad (fun i => (h i).fee.torch B) _

lemma pace (v) :
    (r.spine dyad).Pace (pc ∘ n) 5 (fun i => total c h i v) := by
  refine Pace.sum _ (fun σ _ => ?_)
  have hc := chill r c h σ
  exact (((short_pc (fine c h σ) hc v).mono (moderate_t.ell.comp n)).mul
    (hc.c.mono (.const ..))).up (by decide)

lemma gap (v) :
    (r.spine dyad).Dark (t ∘ n) 5
      (fun i => launch B (c i) (h i).fee v - total c h i v) := by
  refine (Dark.sum Finset.univ (fun σ _ =>
    (long_dark (fine c h σ) (chill r c h σ) v).mul_base
      ((chill r c h σ).c.mono (.const ..)))).eqn ?_
  intro i
  simp only [sub_mul, Finset.sum_sub_distrib]
  rfl

def BitsOk (n : ℕ) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ ((Hol.D n)^4)⁻¹ → ∀ l, |(tick n l z : ℝ)| ≤ mesh n

include h in
lemma size (hw : ∀ i, BitsOk (n i)) (σ i) : Size ((c i).views σ) := by
  intro f u l j γ
  obtain ⟨_,_,ok,_,inb⟩ := ((h i).moving σ f u).size
  exact hw i _ (ok _ (inb γ j)) l

variable {r}

lemma pull (cross : Crossing r n) (σ f u) :
    ∃ δ : I → letter.obj.ι → B.Blend,
      (∀ l, (r.spine dyad).Dark n 2 (fun i => δ i l)) ∧
      (∀ l, (r.spine dyad).Pace (pc ∘ n) 2 (fun i => δ i l)) ∧
      Lift r n 3 (fun i l => tap ((c i).views σ) (pair c h σ i) f u l (δ i l)) := by
  obtain ⟨δ,p,d,L⟩ := cross (fun i => (h i).fee) (fun i => (h i).moving σ f u)
  exact ⟨δ,d,p,L _ (probe_base (fine c h σ) (chill r c h σ) f)⟩

lemma half (hw : ∀ i, BitsOk (n i)) (cross : Crossing r n) (σ) :
    ∃ Y : I → letter.obj.ι → B.Blend,
      Lift r n 5 Y ∧
      ∀ l, (r.spine dyad).Dim n 5 2 (fun i =>
        miss (n i) (fun v => period.symm (R v) l) (play c h σ i) (Y i l)) := by
  choose δ dd dp dl using pull c h cross σ
  let w := pair (B := B) c h σ
  have hc := chill r c h σ
  have hf := fine c h σ
  refine ⟨fun i l => response ((c i).views σ) (w i) l (fun f u => δ f u i l) * (w i).last, ?_, ?_⟩
  · exact (Lift.sum Finset.univ fun f _ => Lift.sum Finset.univ fun u _ =>
      (dl f u).mul ((start_clean hf hc u).mono (d_poly_pc.comp n))).mul (hc.c.mono (.const ..))
  · intro l
    have resp := miss_dim hf hc (size c h hw σ) l
      (fun f u => dd f u l) (fun f u => dp f u l)
    refine (resp.mul_pale ((hc.c.mono (.const ..)).pale)).eqn ?_
    intro i
    simp only [miss, sub_mul, Finset.sum_mul, smul_mul_assoc]
    rfl

open Filter

lemma drape (hw : ∀ i, BitsOk (n i)) (cross : Crossing r n) : Drape r n := by
  intro V R K F G P c h X
  choose Y ly mm using half c h hw cross
  have dim (l) : (r.spine dyad).Dim n 5 2 (fun i =>
      miss (n i) (fun v => period.symm (R v) l) (total c h i) (∑ σ, Y σ i l)) := by
    refine (Dim.sum (fun σ => mm σ l)).eqn ?_
    intro i
    simp only [miss,total,Finset.smul_sum,Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
  have le : 0+5 ≤ 10 := by decide
  exact ⟨_, (Lift.sum Finset.univ (fun σ _ => ly σ)).up (by decide),
    cheap_X (pace r c h) (gap r c h) le,
    fun l => (quality (pace r c h) (dim l) le).cheap n (.refl _),
    fun l => discrepancy (pace r c h) (gap r c h) le (dim l)⟩

end Drape

/-- Mixture-level decoder for a framed column. -/
public theorem drape (r : B.Rail 1) :
    ∃ n₀, ∀ {I : Type} (n : I → ℕ), (∀ i, n₀ ≤ n i) → Drape r n := by
  obtain ⟨n₁,h₁⟩ := crossing r
  obtain ⟨n₂,h₂⟩ := Filter.eventually_atTop.mp tick_bound
  refine ⟨max n₁ n₂, fun n h => ?_⟩
  exact Drape.drape (fun i => h₂ _ ((le_max_right ..).trans (h i)))
    (h₁ n (fun i => (le_max_left ..).trans (h i)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY
