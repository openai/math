module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Material
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Kit.Slice

/-!
## Bundle slice material and choose tile profiles

General bundling of panels, then application to slice palettes
to obtain `Material`: the required macro palettes for tile and path.
-/

set_option synthInstance.maxSize 4096

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer
noncomputable section

variable {P D S : Type} {dem : D → Bool → P} {sup : S → Bool → P}

namespace Panel

variable {I J : Type}

def part (x : Ports (I × J) D) (i : I) : Ports J D :=
  fun d b j ↦ x d b (i,j)

theorem tied_parts (m : I × J → Bool) (x) :
    Tied m x ↔ ∀ i, Tied (fun j ↦ m (i,j)) (fun b j ↦ x b (i,j)) := by
  simp [Tied,Canon,funext_iff,forall_and]

variable [Fintype I]

theorem wires_parts (m : D → I × J → Bool) (x) :
    wires m x = ∏ i, wires (fun d j ↦ m d (i,j)) (part x i) := by
  simp_rw [wires,tied_parts]
  rw [forall_comm,test_all]
  rfl

def bundle (a : I → Panel J dem sup) : Panel (I × J) dem sup where
  mask j t := (a t.1).mask j t.2
  gate p x y := ∏ i, (a i).gate p (part x i) (part y i)
  dig _ _ _ := Dig.prod fun i ↦ (a i).dig ..
  stamp := ∑ i, (a i).stamp
  canonical := by
    rintro x y j h ⟨i,k⟩
    exact (a i).canonical (x := part x i) (y := part y i) j
      (fun z ↦ h (Finset.prod_eq_zero (Finset.mem_univ i) z)) k
  loc := by
    intro p x x' y y' hx hs ht
    refine Finset.prod_congr rfl fun i _ ↦ (a i).loc ?_ ?_ ?_
    · exact fun d b e ↦ funext fun k ↦ congrFun (hx d b e) (i,k)
    · exact fun j e ↦ funext fun k ↦ congrFun (hs j e) (i,k)
    · exact fun j e ↦ funext fun k ↦ congrFun (ht j e) (i,k)

variable [Fintype J]

theorem bundle_width (a : I → Panel J dem sup) :
    (bundle a).width = ∑ i, (a i).width := by
  funext j
  rw [width,pop_prod,Finset.sum_apply]
  rfl

variable [DecidableEq I] [DecidableEq J]
variable [Fintype P] [Fintype S] [DecidableEq S]

theorem bundle_eval (a : I → Panel J dem sup) (x) :
    (bundle a).eval x = ∏ i, (a i).eval (part x i) := by
  let e : (S → I × J → Bool) ≃ (I → S → J → Bool) :=
    { toFun y i j k := y j (i,k)
      invFun y j t := y t.1 j t.2
      left_inv _ := rfl
      right_inv _ := rfl }
  unfold eval
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv e _ _ fun y ↦ ?_
  unfold run
  symm; rw [Finset.prod_comm]; rfl

theorem bundle_palette {L : Type} [Fintype L] (a : L → Panel J dem sup)
    (x : Ports (I × J) D) :
    palette (fun l : I → L ↦ bundle (fun i ↦ a (l i))) x = ∏ i, palette a (part x i) := by
  unfold palette
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [bundle_eval, map_prod, Finset.prod_mul_distrib]
  congr 1
  exact Stamp.term_sum _ _

end Panel

namespace Pay

theorem part {I J Ω : Type} {Γ : Info Ω} {x : Ω → Ports (I × J) D}
    (h : Pay Γ 0 x) (i) :
    Pay Γ 0 (fun ω ↦ Panel.part (x ω) i) :=
  .all fun d ↦ .all fun b ↦ ((h.app d).app b).reindex _

end Pay

namespace Kit
open Motif
open Fintype (card)

variable {s : Kit}

namespace Source

variable [Fintype P] [Fintype S] [DecidableEq S]
variable {R : ℕ} (d : s.Source dem sup R)

def large (l : s.Label) : Panel s.Z dem sup :=
  Panel.bundle fun i ↦ d.slice (l i)

theorem large_width (l) :
    (d.large l).width = ∑ i, (d.move (l i)).width := by
  rw [large, Panel.bundle_width]
  exact Finset.sum_congr rfl fun i _ ↦ funext (d.slice_width _)

theorem stamp (l) :
    (d.large l).stamp = ∑ i, (d.slice (l i)).stamp := rfl

theorem bound (l i) : (d.large l).stamp i ≤ (R^3+1)*s.p := by
  rw [stamp,Finset.sum_apply]
  refine (Finset.sum_le_sum (fun _ _ ↦ d.slice_bound _ i)).trans ?_
  simp [mul_left_comm s.reps,s.reps_eq]

theorem accurate_large [Nonempty P] {r : ℕ} (hr : Expansion.rate s.A r s.D ≤ R)
    {X : Type} (family : X → s.Source dem sup R) (x : X → Ports s.Z D) :
    Accurate s.D s.A s.p r
      (fun a ↦ wires (fun k ↦ s.band ((family a).w k)) (x a))
      (fun a ↦ palette (family a).large (x a)) := by
  have h := (accurate hr (fun t : X × Fin s.reps ↦ family t.1)
    (fun t ↦ Panel.part (x t.1) t.2)).replicate (fun a i ↦ (a,i))
  rw [Fintype.card_fin, s.reps_eq] at h
  refine h.congr (fun a ↦ ?_) (fun a ↦ ?_)
  · exact (Panel.wires_parts (fun k ↦ s.band ((family a).w k)) (x a)).symm
  · exact (Panel.bundle_palette (family a).slice (x a)).symm

theorem computes [Fintype D]
    (f : s.Color → s.Source dem sup R)
    (dSmall : card D ≤ s.B^8)
    (sSmall : card S ≤ s.B^8)
    (rSmall : R^100 ≤ s.n)
    {Ω : Type} {Γ : Info Ω}
    {c : Ω → s.Color} (hc : Pay Γ 0 c)
    {l : Ω → s.Label} (hl : Pay Γ 0 l) :
    Computes Γ (fun ω ↦ (f (c ω)).large (l ω)) s.work := by
  have rep (i : s.Rep) := computesSlice f dSmall sSmall rSmall hc (hl.app i)
  constructor
  · apply Pay.start
    buy masks := Pay.pi fun i ↦ (rep i).mask
    refine .finish (Pay.all fun j ↦ Pay.all fun t ↦ ((masks.app t.1).app j).app t.2) ?_
    lane_cost s
  · refine ((Pay.pi fun i ↦ (rep i).stamp).sumStamp s.low ?_).mono ?_
    · intro ω j
      rw [← Finset.sum_apply, ← stamp]
      exact ((f (c ω)).bound _ _).trans_lt (by lane_cost s [rSmall])
    lane_cost s
  · intro p x y hx hy
    refine ((Pay.pi fun i ↦ (rep i).gate p (hx.part i) (hy.part i)).prodSign).mono ?_
    lane_cost s

end Source

variable (s : Kit)

def firstSource : s.Source (dem₁ (k := s.k)) sup₁ s.R₁ where
  w := s.F.w₁ s.u
  fits := s.w₁_le
  t := s.tile
  good := s.tile_ok.toMicro

def secondSource (c : s.Color) :
    s.Source (dem₂ (k := s.k) (L := s.F.L)) sup₂ s.R₂ where
  w := s.F.w₂ c s.u
  fits := s.w₂_le c
  t := s.path c
  good := (s.path_ok c).toMicro

abbrev tilePanel := s.firstSource.large
abbrev pathPanel (c) := (s.secondSource c).large

/-! Pricing -/

theorem cost₁_sum (w : s.Rep → Supply₁ s.k → ℕ) :
    s.F.cost₁ (∑ i, w i) = ∑ i, s.F.cost₁ (w i) := by
  simp_rw [Frame.cost₁,Finset.sum_apply,Nat.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem cost₂_sum (w : s.Rep → Supply₂ s.k s.F.L → ℕ) :
    s.F.cost₂ (∑ i, w i) = ∑ i, s.F.cost₂ (w i) := by
  simp_rw [Frame.cost₂,Finset.sum_apply,Nat.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem across (b : ℝ) :
    ∑ _ : Fin s.reps, b*s.e = b*s.p := by
  simp [mul_left_comm (s.reps : ℝ), ← Nat.cast_mul, s.reps_eq]

theorem price₁ (l) :
    s.F.cost₁ (s.tilePanel l).width ≤
      s.F.b₁ * s.p + s.F.C * (s.tilePanel l).stamp.charge := by
  rw [tilePanel, Source.large_width, Source.stamp, s.cost₁_sum, Stamp.charge_sum,
    Nat.cast_sum, Finset.mul_sum, ← s.across, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ s.tile_ok.cost (s.firstSource.dec (l i))

theorem price₂ (c l) :
    s.F.cost₂ (s.pathPanel c l).width ≤
      s.F.b₂ * s.F.L * s.p + s.F.C * (s.pathPanel c l).stamp.charge +
        (if c = none then (s.F.C : ℝ)*s.p else 0) := by
  have surcharge :
      (∑ _ : Fin s.reps, if c = none then (s.F.C : ℝ)*s.e else 0) =
        (if c = none then (s.F.C : ℝ)*s.p else 0) := by
    split
    · exact s.across _
    · simp
  rw [pathPanel, Source.large_width, Source.stamp, s.cost₂_sum, Stamp.charge_sum,
    Nat.cast_sum, Finset.mul_sum, ← surcharge, ← s.across,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦
    (s.path_ok c).cost ((s.secondSource c).dec (l i))

/-! Choosing tile profiles -/

def capDir (c : s.Color) (d) := s.F.wt c d * (s.reps*s.u)

def used (l) (d) := (s.tilePanel l).width (.inr d)

theorem directional (l) :
    ∑ d, s.used l d ≤ s.k * (s.F.D * (s.reps * s.u)) := by
  simp_rw [used,tilePanel,Source.large_width,Finset.sum_apply]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ : Fin s.reps, s.k * s.e :=
      Finset.sum_le_sum fun i _ ↦ s.tile_ok.oriented (s.firstSource.dec (l i))
    _ = _ := by simp [e]; ac_rfl

def covers (l) (p) := decide (∀ d, s.used l d ≤ s.capDir (some p) d)

theorem exists_cover (l) : ∃ p, s.covers l p := by
  simp only [covers,decide_eq_true_eq]
  exact s.F.cover (s.directional l)

def pick (b : s.F.Profile → Bool) : s.F.Profile :=
  if h : ∃ p, b p then h.choose else (s.exists_cover (fun _ ↦ 0)).choose

def profile (l) := s.pick (s.covers l)

theorem covers_profile (l d) :
    s.used l d ≤ s.capDir (some (s.profile l)) d := by
  have h : s.covers l (s.profile l) := by
    rw [profile, pick, _root_.dite_eq_left (s.exists_cover l)]
    exact (s.exists_cover l).choose_spec
  exact (of_decide_eq_true h) d

theorem cover (l c) (h : c = none ∨ c = some (s.profile l)) (j d) :
    (s.tilePanel l).width (.inr d) ≤ pop (s.m₂ c (j, .inr d)) := by
  rw [m₂,s.pop_band (s.w₂_le ..),Frame.w₂, mul_left_comm]
  refine (s.covers_profile l d).trans (Nat.mul_le_mul_right _ ?_)
  rcases h with rfl|rfl
  · rw [s.F.wt_none]; exact s.F.wt_le ..
  · exact le_rfl

variable {Ω : Type} {Γ : Info Ω}

theorem tileComputes {l} (hl : Pay Γ 0 l) :
    Computes Γ (fun ω ↦ s.tilePanel (l ω)) s.work :=
  Source.computes (fun _ ↦ s.firstSource)
    (by lane_cost s) (by lane_cost s) (by kit_bounds s) (.const none) hl

theorem pay_profile {l} (hl : Pay Γ 0 l) :
    Pay Γ (s.n^60*s.p) (fun ω ↦ s.profile (l ω)) := by
  have cap : card s.Z < 2^s.low := by lane_cost s
  apply Pay.start
  buy masks := (s.tileComputes hl).mask
  buy counts := Pay.pi fun d ↦ (masks.app (.inr d)).pop s.low cap
  buy flags := Pay.pi fun p ↦
    (Pay.pi fun d ↦ (counts.app d).le (.const (s.capDir (some p) d)) s.low
      (fun _ ↦ (pop_le _).trans_lt cap) ?_).forall
  · intro _
    unfold capDir
    kit_bounds s [s.F.wt_le (some p) d]
  refine .finish (s.lookup flags s.pick (thinBits _) (s.thinProfile.fits _) ?_ ?_) ?_
  all_goals lane_cost s (unfold := [small])

end Kit
end

namespace Kit
open Motif

/-- Supply of macro palettes. -/
public theorem haveMaterial (s : Kit) : Nonempty s.Material := by
  have : Nonempty (Party₁ s.k) := ⟨false,.center⟩
  have one := Source.accurate_large s.rate₁ (fun _ ↦ s.firstSource) id
  have two := Source.accurate_large s.rate₂
    (fun p : s.Color × s.Pins₂ ↦ s.secondSource p.1) Prod.snd
  refine ⟨{
    one := s.tilePanel
    two := s.pathPanel
    key := s.profile
    accurate₁ := one
    accurate₂ := two
    price₁ := s.price₁
    price₂ := s.price₂
    cover := s.cover
    bound₁ := s.firstSource.bound
    bound₂ := fun c ↦ (s.secondSource c).bound
    compute₁ := s.tileComputes
    compute₂ := fun hc hl ↦ Source.computes s.secondSource ?_ ?_ ?_ hc hl
    pay_key := s.pay_profile
  }⟩
  all_goals lane_cost s

end Kit
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer
