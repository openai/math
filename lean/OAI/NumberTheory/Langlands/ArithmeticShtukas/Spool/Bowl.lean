module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.AuthenticPolicy.FullPolicy
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Cup
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.District
public import OAI.NumberTheory.Langlands.LieQuotient.Quotient
import OAI.NumberTheory.Langlands.AdeleDiscrete
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Pottery
import OAI.NumberTheory.Langlands.LieQuotient.BasisRelative

/-! Cups on sufficiently fine Lie quotients. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool

open Pulse GlobalLanglandsGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasPicard K]
variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {S : Finset Nat.Primes}
variable (d : District g.split S)

local notation "ZF₀" => ZF K g.i
local notation "ι" => ZF.subtype K g.i
local notation "V" => veil g.E S
local notation "π" => picard K g.i

@[expose]
def Near (z : ZF₀) : Prop :=
  |z.1.toAdd| < d.jitter ∧ ∀ v ∈ V, v * (π z)⁻¹ ∈ d.zone

structure Bowl (q : LieQuotient K) (c : Cup q.G) : Prop where
  span : c.height = d.span
  near (z) : TimeGroup.map q.proj z ∈ c.hot →
    ∃ x, ι x = z ∧ Near d x
  stable (x) : π x ∈ V → ∀ y ∈ c.hot, TimeGroup.map q.proj (ι x) * y ∈ c.hot

private theorem open_near : IsOpen {x : ZF₀ | Near d x} := by
  unfold Near
  refine (isOpen_lt (f := fun x : ZF₀ => |x.1.toAdd|) (g := fun _ => d.jitter) (by fun_prop) continuous_const).inter (isOpen_iff_forall_mem_open.mpr ?_)
  intro x hx
  obtain ⟨U,W,hU,_,h1,h2,h3⟩ := generalized_tube_lemma (isCompact_singleton (x := x))
    (compact_veil g.E S)
    (d.open_zone.preimage (f := fun (p : ZF₀ × IdeleClass g.E) => p.2 * (π p.1)⁻¹) (by fun_prop))
    (by rintro ⟨y,z⟩ ⟨rfl,hz⟩; exact hx z hz)
  exact ⟨U,fun y hy z hz => h3 (a := (y,z)) ⟨hy,h2 hz⟩, hU,h1 rfl⟩

variable [Picard K]

private theorem veil_zero {x : ZF₀} (hx : π x ∈ V) : x.1 = 1 :=
  (Picard.time _ _).symm.trans (time_veil hx)

private theorem compact_quiet : IsCompact {x : ZF₀ | π x ∈ V} :=
  (isCompact_singleton (x := 1) |>.prod isCompact_univ).of_isClosed_subset
    ((compact_veil ..).isClosed.preimage (π).continuous)
    (fun _ hx => ⟨veil_zero hx, trivial⟩)

private theorem quiet_near {x y : ZF₀} (hx : π x ∈ V) (hy : Near d y) : Near d (x * y) := by
  constructor
  · simpa [veil_zero hx] using hy.1
  · intro v hv
    rw [map_mul, mul_inv, ← mul_assoc]
    exact hy.2 _ ((V).mul_mem hv ((V).inv_mem hx))

variable [Evaluators K] [LevelPolicy K] [AuthenticPolicy g K] {d}

omit [Picard K] in
private theorem quiet_policyLevel (hs : g.S₀ ⊆ S)
    (k : K) (hk : k ∈ policyLevel K S) :
    (1,k) ∈ ι '' {x : ZF₀ | Near d x} := by
  let u : KF K g.i := ⟨k,AuthenticPolicy.small g hs hk⟩
  obtain ⟨y,hy,hb,eq⟩ := AuthenticPolicy.units g hs u hk
  have hv : π (1,u) ∈ V := mem_veil.mpr ⟨y, ⟨hy,hb⟩, eq⟩
  exact ⟨(1,u), ⟨by simpa using d.tolerance,
    fun v hw => d.large ((V).mul_mem hw ((V).inv_mem hv))⟩, rfl⟩

variable (K d)

theorem bowls (hs : g.S₀ ⊆ S) :
    ∃ q : LieQuotient K, policyLevel K S ≤ q.proj.ker ∧
      ∀ e : ℝ, 0 < e → e ≤ 1 →
        ∃ c, Bowl d q c ∧ c.Full e := by
  obtain ⟨U,W,hU,hW,h1,h2,h3⟩ := generalized_tube_lemma (isCompact_singleton (x := 1))
    (policyLevel_closed (K := K) (S := S) |>.isCompact)
    ((ZF.subtype_isOpenEmbedding K g.i).isOpenMap _ (open_near d))
    (by rintro ⟨t,k⟩ ⟨rfl,hk⟩; exact quiet_policyLevel hs k hk)
  obtain ⟨q,N,hq,hN,hN1,hNW⟩ :=
    LieQuotient.basis_relative (policyLevel K S) policyLevel_closed hW h2
  refine ⟨q,hq,fun e he he' => ?_⟩
  let p := TimeGroup.map q.proj
  obtain ⟨T,hT,hT1,hsub⟩ := exists_compact_subset (x := (1 : TimeGroup q.G))
    (hU.prod hN) ⟨h1 rfl,hN1⟩
  let i := p.comp (ι)
  obtain ⟨c,f,hc,rim,stable⟩ := pottery isOpen_interior ⟨_,hT1⟩
    (hT.closure_of_subset interior_subset) (compact_quiet.image i.continuous)
    (by exact ⟨1,by simp,map_one i⟩)
    (by rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
        exact ⟨x*y,by change π (x*y) ∈ V; rw [map_mul]; exact (V).mul_mem hx hy,map_mul i _ _⟩)
    d.pos he he'
  refine ⟨c,⟨hc,?_,fun x hx => stable _ ⟨_,hx,rfl⟩⟩,f⟩
  intro z hz
  obtain ⟨_,⟨x,hx,rfl⟩,y,hy,eq⟩ := rim ▸ c.inside hz
  let w := (ι x)⁻¹ * z
  have hwy : p w = y := by
    change p (ι x) * y = p z at eq
    rw [map_mul, map_inv, ← eq, inv_mul_cancel_left]
  obtain ⟨ht,hk⟩ := hsub (interior_subset (hwy.symm ▸ hy))
  obtain ⟨v,hv,e⟩ := h3 (a := w) ⟨ht,hNW hk⟩
  exact ⟨x*v,by rw [map_mul,e]; exact mul_inv_cancel_left ..,quiet_near d hx hv⟩


end OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool
