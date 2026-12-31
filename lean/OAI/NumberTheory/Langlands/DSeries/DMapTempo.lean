module

public import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
public import OAI.NumberTheory.Langlands.Moves
import OAI.NumberTheory.Langlands.Price.Comparison

/-! # Transfer along matched families -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.DSeries

open CategoryTheory Filter Topology

variable {I J : Type*} {U : UFrame I} {V : UFrame J}
variable {C : I → TriCat.{0}} {D : TriCat.{0}} {P : Price D}

/-- A family and an object with matching price signature at the limit. -/
structure Stamp (s : DSeries U C) (P : Price D) (x : ∀ i, C i) (y : D) : Prop where
  bulk : s.Bulk x
  tendsto_Z : Tendsto (fun i => (s.d i).Z (x i)) U.f (𝓝 (P.Z y))
  tendsto_mass : Tendsto (fun i => (s.d i).mass (x i)) U.f (𝓝 (P.mass y))
  tendsto_r (p) : Tendsto (fun i => (s.d i).r p (x i)) U.f (𝓝 (P.r p y))

abbrev always (U : UFrame I) (P : Price D) :=
  DSeries.now U (fun _ => D) (fun _ => P)

theorem stamp_always (U : UFrame I) (P : Price D) (y : D) :
    (always U P).Stamp P (fun _ => y) y where
  bulk := by
    obtain ⟨a,b,h⟩ := P.bounded y
    exact ⟨⟨a,b, Eventually.of_forall (fun _ => h)⟩,
      P.mass y, Eventually.of_forall (fun _ => le_rfl)⟩
  tendsto_Z := tendsto_const_nhds
  tendsto_mass := tendsto_const_nhds
  tendsto_r _ := tendsto_const_nhds


/-- Reindex a series by an ultrafilter map. -/
@[instance_reducible] def along (s : DSeries U C) {p : J → I} (h : Tendsto p V.f U.f) :
    DSeries V (fun j => C (p j)) where
  d j := s.d (p j)
  bddK := ⟨_, h.eventually s.bddK.choose_spec⟩

theorem now_along (F : ∀ i, Price (C i)) {p : J → I} (h : Tendsto p V.f U.f) :
    (now U C F).along h = now V _ (fun j => F (p j)) := rfl

variable {s : DSeries U C} {x : ∀ i, C i} {y : D}

theorem Bulk.along (b : s.Bulk x) {p : J → I} (h : Tendsto p V.f U.f) :
    (s.along h).Bulk (fun j => x (p j)) := by
  obtain ⟨⟨_,_,u⟩,_,t⟩ := b
  exact ⟨⟨_,_,h.eventually u⟩, _,h.eventually t⟩

theorem Neg.along (n : s.Neg x) {p : J → I} (h : Tendsto p V.f U.f) :
    (s.along h).Neg (fun j => x (p j)) := n.comp h

namespace Stamp

variable (a : s.Stamp P x y)
include a

theorem Z : s.Z x = P.Z y := tendsto_nhds_unique a.bulk.tendsto_Z a.tendsto_Z

theorem mass : s.mass x = P.mass y := tendsto_nhds_unique a.bulk.tendsto_mass a.tendsto_mass

theorem r (p : ℝ) : s.r p x = P.r p y :=
  tendsto_nhds_unique (a.bulk.tendsto_r p) (a.tendsto_r p)


theorem of_iso {z} (e : y ≅ z) : s.Stamp P x z where
  bulk := a.bulk
  tendsto_Z := by rw [← P.Z_iso e]; exact a.tendsto_Z
  tendsto_mass := by rw [← P.mass_iso e]; exact a.tendsto_mass
  tendsto_r p := by rw [← P.r_iso p e]; exact a.tendsto_r p

theorem along {p : J → I} (h : Tendsto p V.f U.f) :
    (s.along h).Stamp P (fun j => x (p j)) y where
  bulk := a.bulk.along h
  tendsto_Z := a.tendsto_Z.comp h
  tendsto_mass := a.tendsto_mass.comp h
  tendsto_r _ := (a.tendsto_r _).comp h

theorem ge_iff {p} : s.Ge p x ↔ P.Ge p y := by
  simp only [a.bulk.ge_iff_r,P.ge_iff_r,a.r]

theorem low_iff {p} : s.Low p x ↔ P.Low p y := by
  simp only [a.bulk.low_iff_r,P.low_iff_r,a.r]

end Stamp
end OAI.NumberTheory.Langlands.DSeries

namespace OAI.NumberTheory.Langlands.DSeries

open CategoryTheory DG Filter Topology

variable {I : Type*} {U : UFrame I}
variable {A B : I → DGCat.{0}} [∀ i, Stable (A i)] [∀ i, Stable (B i)]
variable {X Y : DGCat.{0}} [Stable X] [Stable Y]
variable (s : DSeries U (fun i => (A i).triCat)) (t : DSeries U (fun i => (B i).triCat))

/-- Every X-object and its image under F have simultaneous price signatures represented via f. -/
def Gives (f : ∀ i, A i ⟶ B i)
    (P : Price X.triCat) (Q : Price Y.triCat) (F : X ⟶ Y) : Prop :=
  ∀ z, ∃ x, s.Stamp P x z ∧ t.Stamp Q (fun i => (f i).obj (x i)) (F.obj z)

/-- Hypotheses for transfer as display with scale r. -/
structure Times (f : ∀ i, A i ⟶ B i) (r : ℝ) : Prop where
  pos : 0 < r
  moves : ∃ k, s.Moves t (fun i => (f i).h) 0 k
  scale : ∃ a : I → ℝ, Tendsto a U.f (𝓝 r) ∧
    ∀ᶠ i in U.f, ∀ x, (t.d i).Z ((f i).obj x) = a i * (s.d i).Z x

variable {s t} {P : Price X.triCat} {Q : Price Y.triCat}
variable {f : ∀ i, A i ⟶ B i} {F : X ⟶ Y}
variable {r d k : ℝ}

namespace Gives

variable (g : s.Gives t f P Q F)
include g


theorem mass (h : s.Moves t (fun i => (f i).h) d k) (z) :
    Q.mass (F.obj z) ≤ k * P.mass z := by
  obtain ⟨x,a,b⟩ := g z
  rw [← a.mass, ← b.mass]
  exact h.mass a.bulk

theorem charge (h : s.Times t f r) (z) : Q.Z (F.obj z) = r * P.Z z := by
  obtain ⟨x,a,b⟩ := g z
  obtain ⟨_,ta,e⟩ := h.scale
  exact tendsto_nhds_unique_of_eventuallyEq b.tendsto_Z (ta.ofReal.mul a.tendsto_Z)
    (e.mono fun i e => e (x i))

variable [U.CI]

theorem sends (h : s.Moves t (fun i => (f i).h) d k) : P.Sends Q F.h d where
  ge _ z hz := by
    obtain ⟨_,a,b⟩ := g z
    exact b.ge_iff.mp (h.ge a.bulk (a.ge_iff.mpr hz))
  low _ z hz := by
    obtain ⟨_,a,b⟩ := g z
    exact b.low_iff.mp (h.low a.bulk (a.low_iff.mpr hz))

theorem toll (h : s.Moves t (fun i => (f i).h) d (Real.exp d)) : F.Toll P Q d :=
  ⟨g.sends h,g.mass h⟩

theorem shows (rflx : P.Regular) (h : s.Times t f r) : F.Shows P Q r := by
  obtain ⟨_,m⟩ := h.moves
  have strict := (g.sends m).strict_of_regular F.exact rflx (g.mass m)
  exact ⟨h.pos,g.charge h,fun _ _ u => by simpa using strict.high u,
    fun _ _ u => by simpa using strict.low u⟩

end Gives

variable {p : ∀ i, Price (A i).triCat} {q : ∀ i, Price (B i).triCat}

theorem moves_of_toll (h : ∀ᶠ i in U.f, (f i).Toll (p i) (q i) d) :
    (now U _ p).Moves (now U _ q) (fun i => (f i).h) d (Real.exp d) :=
  h.mono fun i a => Price.moves_delay (f i).exact a.sends a.mass

theorem times_of_shows {a : I → ℝ} (tr : Tendsto a U.f (𝓝 r)) (pos : 0 < r)
    (h : ∀ᶠ i in U.f, (f i).Shows (p i) (q i) (a i)) :
    (now U _ p).Times (now U _ q) f r where
  pos := pos
  moves := by
    obtain ⟨u,hu⟩ := exists_gt r
    use u
    filter_upwards [h,tr.eventually (gt_mem_nhds hu)] with i t l
    exact Price.moves_delay (f i).exact t.sends (fun x => (t.mass x).trans_le
      (mul_le_mul_of_nonneg_right l.le ((p i).mass_nonneg _)))
  scale := ⟨a,tr,h.mono fun _ t => t.charge⟩

theorem times_of_shows_const (h : ∀ᶠ i in U.f, (f i).Shows (p i) (q i) r) :
    (now U _ p).Times (now U _ q) f r :=
  times_of_shows tendsto_const_nhds h.exists.choose_spec.pos h

end OAI.NumberTheory.Langlands.DSeries
