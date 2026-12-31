module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Radiance
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Loom
public import OAI.NumberTheory.Langlands.Shutter.Glimpse.GlimpseMap

/-! Vertical and horizontal certificates. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Shutter
open Filter hiding map_inf map_bot
variable {B : Base} {G : Type} [Fintype G] [Coherent B.R]
variable {A T : B.R.Bundle} {S : SectorRay B G} [∀ i, (S.v i).canSpec.Good]
  {f : Mor A.gen T.gen} {ι : Type} [Fintype ι]

omit [Fintype G] [Coherent B.R] in
lemma Stays.map {b : Shutter A.gen} (p : Stays S b) {j} (h : Carries A T j) :
    Stays S (b.map j) := by
  intro i x y l
  obtain ⟨r,e⟩ := h.loc _ (S.v i).canSpec x y
  apply persists_of_inf
  rw [Specialization.coe_spMono,map_lit,map_dim,e,e,←map_inf]
  have z := (p i x y l).disjoint.eq_bot
  rw [Specialization.coe_spMono] at z
  rw [z,map_bot]

abbrev MDS.monoLine {C : Ac} [Abel C] [Measured C] [LengthComplete C]
    {X : C} (a : MDS X) :=
  a.flip Station.zero.finite

variable (u : Tuck S A T f)

/-- Paid up to any strictly smaller amount, at the localization. -/
def Tuck.Run (i : G) (g : Glimpse A.gen) (s : ℝ) :=
  ∀ t < s, ∀ᶠ V in g.f, u.Pays i V t

structure Flash (r : Rack A.gen ι) (c : ι → ℝ) : Prop where
  stays j t : Stays S ((r.ax j).monoLine t)
  pay i {l : Glimpse A.gen} {z : ι → ℝ}
    (read : ∀ j, l.Value (r.ax j).monoLine (z j)) : u.Run i l (S.rate c i z)

structure Glow (v : Loom A.gen ι) (c : ι → ℝ) (loss mesh : ℝ) : Prop where
  band x : Stays S (v.base.band.pre x)
  stays j t : Stays S ((v.ax j).monoLine t)
  pay {l : Glimpse A.gen} {x} {z : ι → ℝ}
    (bx : l.Value v.base.band.pre x)
    (read : ∀ j, l.Value (v.ax j).monoLine (z j))
    (dec : ∀ j y, l.Reads ((v.ax j).monoLine y)) :
    ∃ r, (∀ i, S.rate c i (fun j => x * z j) ≤ S.rate c i r + mesh) ∧
      ∀ i l' (_ : l' ≤ l), u.Run i l' (S.rate c i r - loss)

variable {A' T' : B.R.Bundle} {f' : Mor A'.gen T'.gen} {u} {u' : Tuck S A' T' f'}

lemma Tuck.Run.tensor {i} {l : Glimpse (A.tensor A').gen} {z z'}
    (p : u.Run i (l.restrict (ambL A A')) z)
    (q : u'.Run i (l.restrict (ambR A A')) z') :
    (u.tensor u').Run i l (z + z') := by
  intro t k
  obtain ⟨a,m,n⟩ := exists_between (sub_lt_iff_lt_add.mpr k)
  have b : t - a < z' := by linarith
  rw [show t = a + (t-a) by ring]
  have left : ∀ᶠ V in l.f, u.Pays _ (Glimpse.hull (ambL A A') V) _ := p a n
  have right : ∀ᶠ V in l.f, u'.Pays _ (Glimpse.hull (ambR A A') V) _ := q _ b
  refine (left.and right).mono fun V h => (h.1.tensor h.2).sub ?_
  rw [← amb_inf A A']
  exact le_inf (Glimpse.le_hull ..) (Glimpse.le_hull ..)

lemma dazzle {v : Loom A.gen ι} {r : Rack A'.gen ι} {c : ι → ℝ} {loss mesh}
    (a : Glow u v c loss mesh) (b : Flash u' r c) :
    Radiance (lace v r) Station.zero (u.tensor u') c (loss + mesh) where
  band x := (a.band x).map (carries_L ..)
  vert j t := (a.stays j t).map (carries_L ..)
  hori j t := (b.stays j t).map (carries_R ..)
  localPay {l x y z} bx vy hz dec {i t} k := by
    obtain ⟨r,p,d⟩ := a.pay (x := x) (z := y)
      (l := l.restrict (ambL A A')) (Glimpse.Value.restrict bx)
      (fun j => Glimpse.Value.restrict (vy j))
      (fun j t => (dec j t).imp Glimpse.restrict_at.mpr Glimpse.restrict_at.mpr)
    apply Tuck.Run.tensor (d i _ (fun _ => id))
      (b.pay i (fun j => Glimpse.Value.restrict (x := z j) (hz j))) t
    rw [←show (fun j => x * y j) + z = fun j => x * y j + z j from rfl,S.rate_add] at k
    linarith [p i]

lemma Glow.earns_top {v : Loom A.gen ι} {c loss mesh e}
    (a : Glow u v c loss mesh) (q : S.Good) (k : loss < e) :
    u.Earns ⊤ (-e) := by
  let M j := (v.ax j).monoLine
  let chart := Set.range v.base.band.pre ∪ ⋃ j, Set.range (M j)
  have vh (x j y) : (v.base.band.pre x).Compat (M j y) :=
    ((v.fit j).band _).flip _ _
  apply Tuck.earns_local (c := chart) (d := chart)
  · intro b p d r
    rcases p with ⟨x,rfl⟩|p
    · rcases r with ⟨y,rfl⟩|r
      · exact v.base.band.compat ..
      · obtain ⟨j,y,rfl⟩ := Set.mem_iUnion.mp r
        exact (vh ..).symm
    obtain ⟨j,y,rfl⟩ := Set.mem_iUnion.mp p
    rcases r with ⟨x,rfl⟩|r
    · exact vh ..
    obtain ⟨i,z,rfl⟩ := Set.mem_iUnion.mp r
    by_cases h : i = j
    · subst i
      exact ((v.ax j).line Station.zero.finite).compat ..
    · exact ((v.cross h).flip Station.zero.finite z).flip ..
  · rintro b (⟨x,rfl⟩|r)
    · exact a.band x
    · obtain ⟨i,z,rfl⟩ := Set.mem_iUnion.mp r
      exact a.stays i z
  · exact le_rfl
  · exact fun _ _ => keeps_top _
  · intro g r
    have val {s} (z : Line A.gen s) (m : ∀ t, z.pre t ∈ chart) :
        ∃ x, g.Value z.pre x :=
      Glimpse.exists_value z.mono _ _ z.bot z.top (fun t => r _ (m t))
    obtain ⟨x,bx⟩ := val v.base.band (fun t => .inl ⟨_,rfl⟩)
    choose y vy using fun j => val ((v.ax j).line Station.zero.finite)
      (fun t => .inr (Set.mem_iUnion.mpr ⟨j,t,rfl⟩))
    obtain ⟨r,_,d⟩ := a.pay bx vy
      (fun j t => r _ (.inr (Set.mem_iUnion.mpr ⟨j,t,rfl⟩)))
    refine ⟨fun i => S.rate c i r - e, ?_, ?_⟩
    · rw [Finset.sum_sub_distrib,q.rate_zero]
      simp [Nat.card_eq_fintype_card,mul_comm]
    · exact fun i l p _ => d i l p _ (sub_lt_sub_left k _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
