module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Tick
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Weft
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Atom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Drama.Annals
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Phase

/-!
# Pure transitivity

In the absolute normalization, transitivity in the triangle test holds
with *all three* widths equal d in the right phase. Ice ideals for these
coupons actually are images of differences `Y(u)-X(u)`.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 Refinement BSDSpec.Timepiece.Comb
open BirchSwinnertonDyer.BSDSpec.Timepiece (depth)
open Hub
open Cyc (Chart)

variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes}

local notation "κ" => Carousel.classic p

variable (M : Refinement R z p p)

local notation "A" => M.drama 1

private lemma iceTriangle (B : Block z Tri) (k : Tri → (κ).K)
    {s : State p Tri} (hs : s.AllLive)
    (C : Chart p) (a : ℤ) :
    let F := (κ).fob ∘ k
    let i := spin C 1 a
    (A).ice B 0 2 (F 0) (F 2) i s ≤
      (A).ice B 0 1 (F 0) (F 1) i s ⊔ (A).ice B 1 2 (F 1) (F 2) i s := by
  intro F i
  let t : Atom p := ⟨C, 1, a⟩
  let f (x : Tri) := M.ψ B (k x) (hs x) t.y
  have step (x y : Tri) (ne : x ≠ y) :
      (A).ice B x y (F x) (F y) i s = imageSubobject (f y - f x).coeHom := by
    have e : t.x = t.y := by simp [Atom.x, t]
    rw [show (A).ice B x y (F x) (F y) i s =
        imageSubobject (M.flake B (k x) (k y) (hs x) (hs y) t).coeHom
        from M.ice_atom B ne _ _ _ _ _ hs,
      flake, e]
  rw [step 0 2 (by decide), step 0 1 (by decide), step 1 2 (by decide),
    show f 2 - f 0 = (f 1 - f 0) + (f 2 - f 1) by abel, End.coeHom_add]
  rw [FM.le_iff]
  intro z hz
  obtain ⟨u, rfl⟩ := (FM.mem_imageSubobject _ _).mp hz
  rw [FM.mem_sup, FM.ap_add]
  exact ⟨_, (FM.mem_imageSubobject _ _).mpr ⟨u, rfl⟩,
    _, (FM.mem_imageSubobject _ _).mpr ⟨u, rfl⟩, rfl⟩

public lemma absolute_transitive_aux :
    ((A).tick κ).base.TransitiveAt p (phase p (depth p)) := by
  intro r hr e q
  obtain ⟨a, ha⟩ := (phase_eq_iff p hr (ratchet_depth_pos _)).mp e
  obtain ⟨C, hc, -⟩ := exists_chartLevel (⊤ : Level p)
  let m : Glaze p := Fur.coupon ⊤ r
  have e : m.pack = spin C 1 a := by
    rw [Glaze.pack, spin_one]
    congr 1
    ext j
    rw [BSpot_apply, ite_eq_left (hc ▸ trivial)]
    change Fur.coupon ⊤ r j = _
    rw [Fur.coupon_top, max_eq_right hr.le, ha, mul_comm]
    rfl
  refine (A).slot_triangle_of_ice (κ).fob q.axis q.kind m.tight m.tight m.tight ?_
  intro S F s B
  rw [e]
  exact iceTriangle M B q.kind (State.canvas_live _ _) C a

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement
