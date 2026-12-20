module
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Chain
public import OAI.NumberTheory.BSD.RADCOM.C03.Cyl.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {G : QGroup}

/-- A profile, a class of tests, and a multiplier. -/
structure Track (G : QGroup) where
  test : Profile G → Prop
  top : Profile G
  ρ : ℝ

namespace Track
variable (T : Track G) {L M : Profile G} {z : Z G} {δ : ℝ}

structure Node (L : Profile G) : Prop where
  test : T.test L
  le : L ≤ T.top

structure Span (L M : Profile G) : Prop where
  lo : T.Node L
  hi : T.Node M
  le : L ≤ M

structure Step (L M : Profile G) (z : Z G) (δ : ℝ) : Prop extends T.Span L M where
  pt : z ∈ T.top.support
  thin : (M - L).ThinAt z δ

def size (L M : Profile G) : ℝ := T.ρ * (M - L).mass

structure Valid : Prop where
  layer : Profile.Layerable T.test
  pos : 0 < T.ρ
  zero : T.Node 0
  top : T.Node T.top


variable {T}

theorem Step.mono (h : T.Step L M z δ) {r : ℝ} (le : δ ≤ r) : T.Step L M z r :=
  ⟨h.toSpan, h.pt, h.thin.mono le⟩

theorem Valid.nonneg (h : T.Valid) (L M) : 0 ≤ T.size L M :=
  mul_nonneg h.pos.le (Profile.mass_nonneg _)

/-- If a quantity decreases at most negligibly on thin steps,
it doesn't decrease at all between any two ordered profiles. -/
theorem Valid.chain_le (h : T.Valid) (s : T.Span L M)
    (f : Profile G → ℝ)
    (step : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ {A B z}, T.Step A B z δ →
      f A - f B ≤ ε * T.size A B) :
    f L ≤ f M := by
  rw [← sub_nonpos, ← zero_mul (T.size L M)]
  apply ge_of_tendsto ((tendsto_nhdsWithin_of_tendsto_nhds
    (s := Set.Ioi 0) tendsto_id).mul_const _)
  filter_upwards [self_mem_nhdsWithin] with e he
  obtain ⟨δ,d,bnd⟩ := step e he
  obtain ⟨n,g,h0,hn,m,u,t,lay⟩ := h.layer.chain s.lo.test s.hi.test s.le d
  have node i : T.Node (g i) := ⟨t i,(u i).trans s.hi.le⟩
  rw [size, Profile.mass_sub s.le, ← h0, ← hn]
  rw [show id e = e from rfl]
  generalize eqn : n = k
  have lk : k ≤ n := eqn.ge
  clear eqn
  induction k with
  | zero => simp
  | succ i ih =>
    obtain ⟨z,pt,thin,-⟩ := lay i lk
    have st : T.Step (g i) (g (i+1)) z δ :=
      ⟨⟨node i,node _,m (Nat.le_succ _)⟩, Profile.support_mono s.hi.le pt,thin⟩
    have inc := bnd st
    rw [size, Profile.mass_sub st.le] at inc
    linear_combination ih (Nat.le_of_succ_le lk) + inc

end Track

variable {W : Coh}

/-- Restrict a cut V to the cylinder of x on the left factor. -/
def atCut (B : W.G.Ob) (V x : W.G.Cut) := V ⊓ x * B.full

/-- Rank balance. -/
structure Balanced (A B : W.G.Ob) (h : ℝ) (V : W.G.Cut) : Prop where
  nonneg : 0 ≤ h
  len_le {x} : x ≤ A.full → len (atCut B V x) ≤ h * len x

structure Tight (A B : W.G.Ob) (h : ℝ) (V x : W.G.Cut) : Prop where
  le : x ≤ A.full
  eq : len (atCut B V x) = h * len x

variable {A B : W.G.Ob} {h : ℝ} {V x y : W.G.Cut}

theorem at_bot (B : W.G.Ob) (V : W.G.Cut) : atCut B V ⊥ = ⊥ := by simp [atCut]

theorem at_full (hV : V ≤ (A * B).full) : atCut B V A.full = V :=
  inf_of_le_left (by rwa [← Ob.full_mul])

theorem at_mono (B : W.G.Ob) (V : W.G.Cut) : Monotone (atCut B V) :=
  fun _ _ hxy => inf_le_inf le_rfl (mul_le_mul_left hxy _)

theorem at_inf (B : W.G.Ob) (V : W.G.Cut) (hx : x ≤ A.full) (hy : y ≤ A.full) :
    atCut B V (x ⊓ y) = atCut B V x ⊓ atCut B V y := by
  simp only [atCut, Cut.inf_mul_cut hx hy (le_refl B.full)]
  symm; rw [inf_inf_inf_comm, inf_idem]

theorem Tight.bot (A B : W.G.Ob) (h : ℝ) (V : W.G.Cut) : Tight A B h V ⊥ :=
  ⟨bot_le, by simp [at_bot]⟩

namespace Balanced
variable (p : Balanced A B h V)
include p

theorem mono {V'} (le : V' ≤ V) : Balanced A B h V' :=
  ⟨p.nonneg, fun hx => (len_mono (inf_le_inf le le_rfl)).trans (p.len_le hx)⟩

theorem square (tx : Tight A B h V x) (ty : Tight A B h V y) :
    Tight A B h V (x ⊓ y) ∧ Tight A B h V (x ⊔ y) ∧
    atCut B V (x ⊔ y) = atCut B V x ⊔ atCut B V y := by
  have il : x ⊓ y ≤ A.full := inf_le_of_left_le tx.le
  have sl := sup_le tx.le ty.le
  have b := len_val (atCut B V x) (atCut B V y)
  rw [← at_inf _ _ tx.le ty.le, tx.eq, ty.eq, ← mul_add, ← len_val x y, mul_add] at b
  have le : atCut B V x ⊔ atCut B V y ≤ atCut B V (x ⊔ y) :=
    sup_le (at_mono _ _ le_sup_left) (at_mono _ _ le_sup_right)
  exact ⟨⟨il, by linarith only [p.len_le il, p.len_le sl, len_mono le, b]⟩,
    ⟨sl, by linarith only [p.len_le il, p.len_le sl, len_mono le, b]⟩,
    (eq_of_len le (by linarith only [p.len_le il, p.len_le sl, b])).symm⟩

end Balanced

private theorem growth {Y : W.G.Cut} (le : x ≤ y) (hy : y ≤ A.full) (hY : Y ≤ B.full)
    (V : W.G.Cut) :
    len (atCut B V y) - len (atCut B V x) ≤
      gap (atCut B V y) (A.cross B x Y) + (len y - len x) * len Y := by
  have cyl : x * B.full ≤ y * B.full := mul_le_mul_left le _
  have inf : atCut B V y ⊓ (x * B.full) = atCut B V x := by
    rw [atCut, inf_assoc, inf_of_le_right cyl]
    rfl
  rw [← inf, ← gap_eq]
  refine (gap_triangle _ ((y * B.full) ⊓ (A.cross B x Y)) _).trans (add_le_add ?_ ?_)
  · simp only [gap, ← inf_assoc, inf_of_le_left (show atCut B V y ≤ y * B.full from inf_le_right),
      le_refl]
  · rw [Cut.mul_inf_cross hy (le.trans hy) le_rfl hY, inf_of_le_right le, inf_of_le_right hY,
      gap_sup', ← gap_of_ge le, ← Cut.gap_mul_right hy (le.trans hy) hY]
    exact gap_anti_right _ (mul_le_mul_right hY x)

/-- Endpoint path, and uniform leakage against these endpoints. -/
structure Strand (T : Track G) (A B : W.G.Ob) (V : W.G.Cut)
    (k : Profile G → W.G.Cut) (h : ℝ) (Y : Z G → W.G.Cut) : Prop extends T.Valid where
  host {L} : T.Node L → k L ≤ A.full
  anti {L M} : T.Span L M → k M ≤ k L
  gap_le {L M} : T.Span L M → gap (k L) (k M) ≤ T.size L M
  Y_le (z) : Y z ≤ B.full
  Y_len (z) : len (Y z) = h
  leak (ε : ℝ) (he : 0 < ε) : ∃ δ > 0, ∀ {L M z}, T.Step L M z δ →
    gap (atCut B V (k L)) (A.cross B (k M) (Y z)) ≤ ε * T.size L M

/-- Full endpoint path. -/
structure Web (T : Track G) (A B : W.G.Ob) (V : W.G.Cut)
    (k : Profile G → W.G.Cut) (h : ℝ) (Y : Z G → W.G.Cut) : Prop
    extends Strand T A B V k h Y where
  high : k 0 = A.full
  low : k T.top = ⊥
  le : V ≤ (A * B).full

variable {T : Track G} {k : Profile G → W.G.Cut} {Y : Z G → W.G.Cut} {L M : Profile G}

namespace Strand

variable (s : Strand T A B V k h Y)
include s

theorem incr (p : T.Span L M) :
    len (atCut B V (k L)) - h * len (k L) ≤ len (atCut B V (k M)) - h * len (k M) := by
  refine s.chain_le p (fun J => len (atCut B V (k J)) - h * len (k J)) ?_
  intro ε he
  obtain ⟨δ,d,l⟩ := s.leak ε he
  refine ⟨δ,d,?_⟩
  intro U W z u
  have g := growth (s.anti u.toSpan) (s.host u.lo) (s.Y_le z) V
  rw [s.Y_len] at g
  linear_combination g + l u

theorem meet (hx : x ≤ A.full) :
    Strand T A B V (fun L => k L ⊓ x) h Y :=
  { s with
    host := fun _ => inf_le_of_right_le hx
    anti := fun p => inf_le_inf (s.anti p) le_rfl
    gap_le := fun p => (gap_inf_right_le ..).trans (s.gap_le p)
    leak := by
      intro ε he
      obtain ⟨δ,d,l⟩ := s.leak ε he
      refine ⟨δ,d,?_⟩
      intro L M z u
      rw [at_inf _ _ (s.host u.lo) hx, Ob.cross_inf_left (s.host u.hi) hx (s.Y_le z)]
      refine (gap_inf_le ..).trans ?_
      have le : atCut B V x ≤ A.cross B x (Y z) := le_sup_of_le_left inf_le_right
      rw [gap_of_le le, add_zero]
      exact l u }

theorem join (p : Balanced A B h V) (tx : Tight A B h V x)
    (tk : ∀ {L}, T.Node L → Tight A B h V (k L)) :
    Strand T A B V (fun L => k L ⊔ x) h Y :=
  { s with
    host := fun l => sup_le (s.host l) tx.le
    anti := fun d => sup_le_sup (s.anti d) le_rfl
    gap_le := fun d => (gap_sup_right_le ..).trans (s.gap_le d)
    leak := by
      intro ε he
      obtain ⟨δ,d,l⟩ := s.leak ε he
      refine ⟨δ,d,?_⟩
      intro L M z u
      rw [(p.square (tk u.lo) tx).2.2, Ob.cross_sup_left]
      refine (gap_sup_le ..).trans ?_
      have le : atCut B V x ≤ A.cross B x (Y z) := le_sup_of_le_left inf_le_right
      rw [gap_of_le le, add_zero]
      exact l u }

end Strand

namespace Web
variable (s : Web T A B V k h Y)
include s

theorem balanced : Balanced A B h V where
  nonneg := by rw [← s.Y_len 1]; exact Cut.len_nonneg _
  len_le hx := by
    have b := (s.meet hx).incr ⟨s.zero, s.top, bot_le⟩
    rw [s.high, s.low, inf_of_le_right hx, bot_inf_eq, at_bot,
      Cut.len_bot, mul_zero, sub_self] at b
    exact sub_nonpos.mp b

theorem len_le : len V ≤ A.rk * h := by
  have le := s.balanced.len_le le_rfl
  rw [at_full s.le, mul_comm] at le
  exact le

theorem tight (lenV : len V = A.rk * h) (l : T.Node L) : Tight A B h V (k L) := by
  refine ⟨s.host l, (s.balanced.len_le (s.host l)).antisymm ?_⟩
  have b := s.incr ⟨s.zero, l, bot_le⟩
  rw [s.high, at_full s.le, lenV, Ob.rk, mul_comm, sub_self] at b
  exact sub_nonneg.mp b

/-- We can intersect Web cuts and targets for a given filtration. -/
theorem inf {V' h' Y'} (s' : Web T A B V' k h' Y')
    {b : ℝ} (hi : ∀ z, len (Y z ⊓ Y' z) = b) :
    Web T A B (V ⊓ V') k b (fun z => Y z ⊓ Y' z) :=
  { s with
    Y_le := fun z => inf_le_of_left_le (s.Y_le z)
    Y_len := hi
    le := inf_le_of_left_le s.le
    leak := by
      intro ε he
      obtain ⟨δ,d,l⟩ := s.leak _ (half_pos he)
      obtain ⟨δ',d',l'⟩ := s'.leak _ (half_pos he)
      refine ⟨min δ δ', lt_min d d', ?_⟩
      intro L M z u
      have e : atCut B (V ⊓ V') (k L) = atCut B V (k L) ⊓ atCut B V' (k L) := by
        symm
        unfold atCut
        rw [inf_inf_inf_comm, inf_idem]
      rw [e, Ob.cross_inf_right (s.host u.hi) (s.Y_le z) (s'.Y_le z)]
      refine (gap_inf_le ..).trans ?_
      linear_combination l (u.mono (min_le_left ..)) + l' (u.mono (min_le_right ..)) }

end Web
end OAI.NumberTheory.BSD.RADCOM.Renew
