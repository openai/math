module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Generate
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.Abel

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

namespace Bar

open Filter

variable {P S B : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
variable {R V : Type} [Ring R] [AddCommGroup V] [Module R V]
variable {E : Type} [AddCommGroup E] [Module R E]
variable (t : Bar P S B) (g : t.Wind)
variable (X : Twist P S → Submodule R E) (M : Twist P S → Submodule R V)

local notation "D" => Twist P S

section

/-- The choice of a component paid with an increment `s`, modulo no increment,
for data which themselves may require a loan `c`. -/
structure Glide (c s d : D) (x y : V) : Prop where
  part : y ∈ M (d+c-s)
  rest : x-y ∈ M d

namespace Glide

variable {M} {c s d e : Twist P S} {x x' y y' : V}

omit [Turn S]

section
omit [Lattice P] [PartialOrder S] [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]

lemma push (h : Glide M c s d x y) (δ : V →ₗ[R] V)
    (dM : ∀ d {x}, x ∈ M d → δ x ∈ M d) :
    Glide M c s d (δ x) (δ y) :=
  ⟨dM _ h.part, by rw [← map_sub]; exact dM _ h.rest⟩

lemma add (h : Glide M c s d x y) (k : Glide M c s d x' y') :
    Glide M c s d (x+x') (y+y') :=
  ⟨(M _).add_mem h.part k.part,
    by rw [add_sub_add_comm]; exact (M _).add_mem h.rest k.rest⟩

lemma sub (h : Glide M c s d x y) (k : Glide M c s d x' y') :
    Glide M c s d (x-x') (y-y') :=
  ⟨(M _).sub_mem h.part k.part,
    by rw [sub_sub_sub_comm]; exact (M _).sub_mem h.rest k.rest⟩

lemma finish (h : Glide M c s d x y) (k : Meet M c s) (hx : x ∈ M d) :
    y ∈ M (d-s) := by
  apply k
  rw [sub_add_cancel, ← add_sub_right_comm]
  exact ⟨h.part, by simpa using (M d).sub_mem hx h.rest⟩

end

lemma up (h : Glide M c s d x y) (m : Monotone M) (de : d ≤ e) :
    Glide M c s e x y :=
  ⟨m (by gcongr) h.part,m de h.rest⟩

lemma of_two (m : Monotone M) {u} (su : s ≤ u) (h : x ∈ two M (d+c) c u) :
    ∃ y, Glide M c s d x y := by
  obtain ⟨z,hz,y,hy,rfl⟩ := Submodule.mem_sup.mp h
  exact ⟨y,m (sub_le_sub_left su _) hy,by simpa using hz⟩

end Glide
end

variable {t g X M}

/-- Packet divisibility instead of surjectivity from a single twist:
lift a single contact cocycle by a twist carrying a chosen packet. No need
for an intermediate sequence of bar complexes (compare SI). -/
theorem Start.divisible (h : Start g X M)
    (δ : V →ₗ[R] V) (dM : ∀ d {x}, x ∈ M d → δ x ∈ M d)
    (r : Pair) {p q} (pq : t.Arms p q) (d : D)
    {x} (hx : x ∈ M d) (dx : δ x ∈ two M d (stitch r p) (stitch r q))
    (s : S) :
    ∃ u, 0 ≤ u ∧ u - s ∈ t.null ∧
      ∃ y ∈ M (d - stitch r u),
        δ y ∈ two M (d - stitch r u) (stitch r p) (stitch r q) ∧
        x-y ∈ two M d (stitch r p) (stitch r q) := by
  let sp := stitch (P := P) r p
  let sq := stitch (P := P) r q
  have zp : 0 ≤ sp := stitch_nonneg.mpr pq.lp
  have zq : 0 ≤ sq := stitch_nonneg.mpr pq.lq
  obtain ⟨a,ha,b,hb,ab⟩ := Submodule.mem_sup.mp dx
  change a ∈ M (d-sp) at ha
  change b ∈ M (d-sq) at hb
  have := g.pins
  obtain ⟨pin,k⟩ := (h.dies d r _ _ pq r.i (by simp) x hx).exists
  let c := mark (S := S) r.i pin.1
  have zc : 0 ≤ c := mark_nonneg.mpr (g.positive pin.2)
  unfold two at k
  rw [add_sub_right_comm, add_sub_right_comm d _ (stitch r q)] at k
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp k
  let t' := δ y - a
  have dy : δ y - t' = a := sub_sub_cancel _ _
  have dz : δ z + t' = b := by
    rw [show t' = δ y - a from rfl, add_sub_assoc', add_comm (δ z), ← map_add, ← ab]
    abel
  have ht : t' ∈ M (d-sp-sq+c) := by
    refine h.meets r pq _ ⟨?_,?_⟩
    · rw [show d-sp-sq+c+sp=d-sq+c by abel, eq_sub_iff_add_eq'.mpr dz]
      exact (M _).sub_mem (h.rise (le_add_of_nonneg_right zc) hb) (dM _ hz)
    · rw [show d-sp-sq+c+sq=d-sp+c by abel]
      exact (M _).sub_mem (dM _ hy) (h.rise (le_add_of_nonneg_right zc) ha)
  obtain ⟨ε,v,u,⟨Ry,Rz,Rt⟩,cap,v0,nv,mv,hu,m⟩ :=
    h.tiny r s pin ((h.divides _ r pin _ hy).and
      ((h.divides _ r pin _ hz).and (h.divides _ r pin _ ht)))
  let su := stitch (P := P) r u
  have le : su ≤ stitch r v := stitch_le_stitch.mpr hu.le
  obtain ⟨y₁,Y⟩ := Glide.of_two h.rise le (Ry cap v v0 nv mv)
  obtain ⟨z₁,Z⟩ := Glide.of_two h.rise le (Rz cap v v0 nv mv)
  obtain ⟨t₁,T⟩ := Glide.of_two h.rise le (Rt cap v v0 nv mv)
  refine ⟨u,hu.nonneg,hu.packet,y₁+z₁,?_,?_,?_⟩
  · exact ((Y.up h.rise (sub_le_self d zp)).add (Z.up h.rise (sub_le_self d zq))).finish m hx
  · refine Submodule.mem_sup.mpr ⟨δ y₁ - t₁, ?_,δ z₁ + t₁, ?_, ?_⟩
    · rw [sub_right_comm]
      apply ((Y.push δ dM).sub (T.up h.rise (sub_le_self _ zq))).finish m
      rw [dy]
      exact ha
    · rw [sub_right_comm]
      apply ((Z.push δ dM).add (T.up h.rise (sub_le_sub_right (sub_le_self _ zp) _))).finish m
      rw [dz]
      exact hb
    · rw [map_add]; abel
  · exact Submodule.mem_sup.mpr ⟨_,Y.rest,_,Z.rest,by abel⟩

end Bar
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
