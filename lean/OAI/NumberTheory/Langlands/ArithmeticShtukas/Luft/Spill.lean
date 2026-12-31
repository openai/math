module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Kite
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Expanding a year into component years

Carry stamps and freight to the expanded era.
Auxiliary ranks need not be strictly preserved.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft

open LatticeModifications Supply PIT
open scoped Ac

open Filter Topology

variable {I : Type} {J : I → Type} (V : ∀ i, UFrame (J i))

structure Align (s : Station I) (t : Station (Sigma J)) : Prop where
  bind : t.U = s.U.bind V
  kit : ∀ᶠ j in t.U.f, t.K j = s.K j.1
  unit : ∀ᶠ j in t.U.f, ∀ m, m.word ⊆ (s.K j.1).tokens → (t.s j).unit m = (s.s j.1).unit m
  face : t.F = s.F
  pad : s.pad ≤ t.pad
  gate : ∀ {m}, s.Gate m → t.Gate m

structure Spill (M : Machine I) (N : Machine (Sigma J)) where
  split (j : Sigma J) : M.N j.1 → N.N j

namespace Spill
variable {V} {s : Station I} {t : Station (Sigma J)}
  {M : Machine I} {N : Machine (Sigma J)} (S : Spill M N)

@[instance_reducible]
def pkt (j : Sigma J) (x : Pkt (M.N j.1) Grade) : Pkt (N.N j) Grade :=
  ⟨x.idx,fun k => ⟨(x.term k).g,S.split j (x.term k).aux⟩⟩

@[instance_reducible]
def batch (x : Batch M.N) : Batch N.N :=
  fun j => S.pkt j (x j.1)

@[instance_reducible]
def stamp (a : Stamp M) : Stamp N where
  mark j := a.mark j.1
  aux j := S.split j (a.aux j.1)

variable (V s t)

structure Pours : Prop extends Align V s t where
  rank (i : I) (x : M.N i) :
    Tendsto (fun k : J i => (N.bench ⟨i,k⟩).rank (S.split _ x)) (V i).f (𝓝 ((M.bench i).rank x))

namespace Pours
variable {V s t S} (p : S.Pours V s t) {a : Stamp M} {b : Batch M.N}
include p

theorem base : Tendsto Sigma.fst t.U.f s.U.f := by
  rw [p.bind]
  exact (s.U.bindFst V).tendsto

theorem allowed {A} (h : Allowed s.U s.K s.F A) :
    Allowed t.U t.K t.F (A ∘ Sigma.fst) where
  valid := (p.kit.and (p.base.eventually h.valid)).mono fun _ z => z.1.symm ▸ z.2
  fits := by rw [p.face]; exact p.base.eventually h.fits

theorem spare {A} (h : RoleSpare s.U A) : RoleSpare t.U (A ∘ Sigma.fst) := by
  obtain ⟨f,h,k⟩ := h
  exact ⟨_,h,p.base.eventually k⟩

theorem near {x y} (h : Near s y x) : Near t (y ∘ Sigma.fst) x where
  supports := p.face.symm ▸ h.supports
  current := by rw [p.face]; exact p.base.eventually h.current
  le := p.base.eventually h.le
  upper c ε g := (p.base.eventually (h.upper c ε g)).mono
    fun _ l => l.trans (add_le_add_left (add_le_add_right p.pad _) _)

theorem fits (h : a.Fits s b) : (S.stamp a).Fits t (S.batch b) :=
  (p.kit.and (p.base.eventually h)).mono fun _ z => z.1.symm ▸ z.2

theorem scaled {r} (h : a.Scaled s r) : (S.stamp a).Scaled t r := by
  have lim : Tendsto ((S.stamp a).scale t) t.U.f (𝓝 r) := by
    intro D hD
    apply Eventually.mp p.unit
    rw [p.bind,UFrame.eventually_bind]
    filter_upwards [h.allowed.valid,h.tends.eventually (eventually_eventually_nhds.mpr hD)] with i hi near
    filter_upwards [((p.rank i (a.aux i)).const_mul _).eventually near] with k hk eq
    simpa [Stamp.scale,Station.unit,stamp,eq _ hi]
  refine ⟨⟨p.allowed h.allowed,?_,p.spare h.spare,⟨_,lim.eventually (ge_mem_nhds (lt_add_one r))⟩⟩,lim⟩
  rw [p.face]
  exact (p.base.eventually h.mark).mono fun _ z => ⟨z.1,p.gate z.2⟩

theorem shoal {x} (h : Shoal s x b) : Shoal t x (S.batch b) := by
  obtain ⟨y,n,l⟩ := h.width
  exact ⟨⟨_,p.near n,p.base.eventually l⟩, p.allowed h.allowed, p.spare h.spare⟩

theorem draft {x} (h : Draftable s x b) : Draftable t x (S.batch b) where
  toShoal := p.shoal h.toShoal
  white := p.face.symm ▸ h.white
  regular := p.base.eventually h.regular
  bound := by
    obtain ⟨c,l⟩ := h.bound
    refine ⟨c+1,?_⟩
    rw [p.bind,UFrame.eventually_bind]
    filter_upwards [l] with i hi
    let f (j : (b i).idx) (k : J i) := (N.bench ⟨i,k⟩).rank (S.split _ ((b i).term j).aux)
    have w := tendsto_finsetSum (f := f) Finset.univ fun _ _ => p.rank _ _
    exact w.eventually (ge_mem_nhds (hi.trans_lt (lt_add_one c)))

theorem swarm {x} (h : Swarm s x b) : Swarm t x (S.batch b) where
  toShoal := p.shoal h.toShoal
  white := p.face.symm ▸ h.white
  markers := by
    obtain ⟨c,l⟩ := h.markers
    refine ⟨c+1,?_⟩
    apply Eventually.mp (p.kit.and p.unit)
    rw [p.bind,UFrame.eventually_bind]
    filter_upwards [l,h.allowed.valid] with i hi ok
    obtain ⟨m,q,a⟩ := hi
    let f (j : (b i).idx) (k : J i) := (N.bench ⟨i,k⟩).rank (S.split _ ((b i).term j).aux) * (s.s i).unit (m j)
    have w := tendsto_finsetSum (f := f) Finset.univ fun _ _ => (p.rank _ _).mul_const _
    filter_upwards [w.eventually (ge_mem_nhds (a.trans_lt (lt_add_one c)))] with k hk e
    refine ⟨m,fun j => ⟨e.1.symm ▸ (q j).1,(q j).2.1.trans (by rw [p.face]),p.gate (q j).2.2⟩,
      le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) hk⟩
    rw [e.2 _ ((q j).1.subset.trans ((b.subset_use ..).trans ok))]
    rfl

end Pours
end Spill
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft
