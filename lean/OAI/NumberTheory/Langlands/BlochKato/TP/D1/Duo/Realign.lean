module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Duo.Recenter
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Regrowth

/-!
# Restore auxiliary cutoffs and discounted movement

In the section diagram thicken each vertex by all second cutoffs
(transition isomorphisms). A movement may use a reduced or mixed fee;
its compatibility follows from standard-tariff compatibility after
arbitrarily increasing the output width (these increases are monic).
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1.Duo

open Scale Studio

variable {K : Type} [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {E : Point}

variable {y : ℕ}

structure Portfolio (T : Zoom E) (q : Floor K) (D D' : Day K E)
    (S : Finset (Place ℚ)) (k : ℝ) (bad : Set ℝ) (R : Rungs K y) where
  sheets : Diagram T D D' S k (Base q y bad R.widths) 0
  left : Steady D
  right : Steady D'
  stand : Stand q D'

variable {T : Zoom E} {q : Floor K} {D D' : Day K E} {S : Finset (Place ℚ)}
  {k : ℝ} {bad : Set ℝ} {R : Rungs K y}
  {b : Boom K} {x z : ℕ} {a c : ℝ} {J : Set (Paint K)} {d e : Paint K}

lemma tariff_pay (S : Finset (Place ℚ)) (k b : ℝ) (ne : x ≠ y)
    (hd : d ∈ R.widths) (he : e ∈ R.widths) :
    ∃ f ∈ R.widths, e ≤ f ∧ d + ENV.tariff K S k x b ≤ f := by
  obtain ⟨n,hn⟩ := exists_nat_ge (k * b)
  let p := tack K x (∑ v ∈ S, n • Pin.base v)
  have hp : p ∈ R.widths := by
    unfold p
    rw [map_sum]
    refine R.widths.sum_mem (fun v _ => ?_)
    rw [map_nsmul]
    exact R.widths.nsmul_mem (R.pin ne v) _
  obtain ⟨f,hf,le,l⟩ := R.join he (R.widths.add_mem hd hp)
  refine ⟨f,hf,le, le_trans (add_le_add le_rfl ?_) l⟩
  apply tack_mono
  refine Finset.sum_le_sum (fun v _ => ?_)
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  exact fun t => mul_le_mul_of_nonneg_right hn (Pin.base_nonneg v t)

namespace Portfolio

variable (g : Portfolio T q D D' S k bad R)

local notation "Good" => Base q y bad R.widths

def iso (γ : ℝ) (h : Good b x c J d) :
    Sec T D x c γ J d ≃ₗ[T.target.R] Sec T D' x c γ J d :=
  (g.left.center T ..).trans ((g.sheets.iso h).trans (g.right.center T ..).symm)

lemma lower (γ : ℝ) (h : Good b x c J d) (v) :
    climb T D' x c γ c 0 J d (g.iso γ h v) =
      g.sheets.iso h (climb T D x c γ c 0 J d v) :=
  (g.right.center T ..).apply_symm_apply _

lemma iso_climb (α γ : ℝ) (h : Good b x a J d) (h' : Good b x c J d)
    (le : a ≤ c) (v) :
    g.iso γ h' (climb T D x a α c γ J d v) =
      climb T D' x a α c γ J d (g.iso α h v) :=
  lowerCube (g.right.center T ..).injective (g.lower α h) (g.lower γ h')
    (g.sheets.iso_raise h h' le) (g.left.climb_square le) (g.right.climb_square le) v

lemma iso_grow (γ : ℝ) (h : Good b x c J d) (h' : Good b x c J e)
    (le : d ≤ e) (v) :
    g.iso γ h' (grow T _ J le 0 v) = grow T _ J le 0 (g.iso γ h v) :=
  lowerCube (g.right.center T ..).injective (g.lower γ h) (g.lower γ h')
    (g.sheets.iso_grow h h' le) (climb_grow T D le) (climb_grow T D' le) v

lemma iso_inlay (γ : ℝ) (h : Good .nil x c ∅ d) (h' : Good b x c J d) (v) :
    g.iso γ h' (inlay T _ (Set.empty_subset J) d 0 v) =
      inlay T _ (Set.empty_subset J) d 0 (g.iso γ h v) :=
  lowerCube (g.right.center T ..).injective (g.lower γ h) (g.lower γ h')
    (g.sheets.iso_inlay h h') (climb_inlay T D _) (climb_inlay T D' _) v

lemma lower_after (γ : ℝ) (h : Good b x c J d) (h' : Good b x c J e)
    (le : d ≤ e) (v) :
    grow T _ J le 0 (climb T D' x c γ c 0 J d (g.iso γ h v)) =
      g.sheets.iso h' (grow T _ J le 0 (climb T D x c γ c 0 J d v)) := by
  rw [g.lower, g.sheets.iso_grow h h']

lemma iso_ride {B : Seam K} {s' t' s t α γ l u b r r'}
    (h : Good (.edge x B.flip s' t') z a {seam x z B} d)
    (h' : Good (.edge z B s t) x c {seam x z B} e)
    (visa : Visa S k x B l u b c a r')
    (L : Crossing D x z B c γ a α r r')
    (M : Crossing D' x z B c γ a α r r')
    (pr : d + r ≤ e) (v) :
    g.iso γ h' (ride T D x z B c γ a α r pr v) =
      ride T D' x z B c γ a α r pr (g.iso α h v) := by
  obtain ⟨f,mem,le,pay⟩ := tariff_pay S k b h'.ne h.mem h'.mem
  rw [← visa.tariff] at pay
  have i : Good (.edge z B s t) x c {seam x z B} f := ⟨h'.toPort,mem⟩
  have inj := g.stand.inj T h'.toPort ((R.flat h'.mem).trans (R.flat mem).symm) le
  exact lowerCube (inj.comp (g.right.center T ..).injective)
    (g.lower α h) (g.lower_after γ h' i le)
    (g.sheets.iso_move h i visa (fun _ h => h) pay)
    (L.after pr le pay) (M.after pr le pay) v

end Portfolio

end OAI.NumberTheory.Langlands.BlochKato.TP.D1.Duo
