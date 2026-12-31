module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Horizon

/-!
# Assembly specifications
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP
open Function Studio DC Local
variable {E : Point} {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {p : ℕ} [Fact p.Prime]

variable {K L : Set D} {a b c d : D} {s t : ℝ}

open Studio.Fabric
namespace Local

universe u

variable {B : Spools E.R D} {n : ℕ → Pin →+o D} {G : ℕ → Globe}

structure Belfry (C : Carillon B n G) (good : ℕ → D → Prop) : Prop where
  works (i) : (G i).Works
  vertical : B.Vertical
  horizon (i M) (p : ℕ) [Fact p.Prime] (U : Spot p) :
    Horizon (B.F M) (U.stepper (n i)) (good i)
  probe (i M) : (C.act i M).Probed (C.clear i M) (good i)
  firm (p : ℕ) [Fact p.Prime] (i j : ℕ) (ne : i ≠ j) (M : Coef)
      (d : D) (t : ℝ) (ht : 0 ≤ t) :
    E.Firm ((B.F M).slot {timer p (n i) t, timer p (n j) t} d)

variable {C : Carillon B n G} {good : ℕ → D → Prop}
variable (H : Belfry C good)
include H

namespace Belfry

theorem taylor (i M) : (C.act i M).Taylor (C.clear i M) :=
  (H.probe i M).taylor
    (Act.similar _ _ (H.works i) (fun _ hd p _ U => (H.horizon i M p U).solid hd))

theorem finish
    (st : ∀ p [Fact p.Prime], Stalks.{u} p)
    (cal : ∀ p [Fact p.Prime] (i M), PPrimary p M →
      (C.act i M).Calibrated (C.clear i M) (st p) (good i)) :
    ∃ L : Chimes C, L.OnAir st :=
  C.chimes_of_audible st H.taylor
    (fun p _ i M hm => (H.probe i M).audible (cal p i M hm))
    (fun p _ i j ne M _ => H.firm p i j ne M)

end Belfry
end Local

namespace Studio.Spools

variable (B : Spools E.R D) {M N P : Coef}

def sMap (f : M →+ N) (K : Set D) (d : D) :
    sheet (B.F M) K d →ₗ[E.R] sheet (B.F N) K d :=
  (B.slot f K d).cycles 0

section
omit [IsOrderedAddMonoid D]
variable (K : Set D) (d : D)

theorem sMap_comp (g : N →+ P) (f : M →+ N) :
    B.sMap (g.comp f) K d = (B.sMap g K d).comp (B.sMap f K d) := by
  rw [sMap,slot_comp]
  rfl

theorem sMap_zero : B.sMap (0 : M →+ N) K d = 0 := by
  rw [sMap,slot_zero]; rfl

theorem sMap_nat (n : ℕ) (x) :
    B.sMap (n • AddMonoidHom.id M) K d x = n • x := by
  rw [sMap,slot_nsmul,slot_id]
  rfl

theorem sKill {n : ℕ} (h : ∀ x : M, n • x = 0)
    (x : sheet (B.F M) K d) : n • x = 0 := by
  have : n • AddMonoidHom.id M = 0 := AddMonoidHom.ext (fun y => h y)
  rw [← B.sMap_nat, this,sMap_zero,LinearMap.zero_apply]

end

end Studio.Spools

namespace Local.Belfry

variable {B : Spools E.R D} {e : ℝ →+o D} {M N P : Coef}
variable {good : D → Prop} (v : B.Vertical)
  (h : ∀ M, Horizon (B.F M) e good)
include v h

theorem sheets (hd : good d) (ht : 0 ≤ t) :
    Spools.PreservesSES (fun M => .of _ (sheet (B.F M) {e t} d))
      (fun f => B.sMap f {e t} d) := by
  intro X Y Z f g inj ex sj
  have reg : (B.F Z).Reg {e t} := by
    intro c hc K sub notMem
    obtain rfl : c = e t := hc
    have : K = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
      notMem ((show x = e t from sub hx) ▸ hx)
    subst K
    exact (B.F Z).monic_empty (map_nonneg _ ht)
  exact (Short.ofSES (v.slot_ses f g inj ex sj reg d)).ses_cycles 0 ((h X).van hd t ht)

end Local.Belfry
namespace Local

variable {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  [Module E.R X] [Module E.R Y] [Module E.R Z]

structure TailRow
    (A : Submodule E.R X) (B : Submodule E.R Y) (C : Submodule E.R Z)
    (f : X →ₗ[E.R] Y) (g : Y →ₗ[E.R] Z) : Prop where
  left {x} : f x ∈ B ↔ x ∈ A
  right {y} : y ∈ B → g y ∈ C
  middle {y} : g y ∈ C → ∃ x, y - f x ∈ B

theorem TailRow.of_ker
    {X' Y' Z' : Type} [AddCommGroup X'] [AddCommGroup Y'] [AddCommGroup Z']
    [Module E.R X'] [Module E.R Y'] [Module E.R Z']
    {f : X →ₗ[E.R] Y} {g : Y →ₗ[E.R] Z}
    {f' : X' →ₗ[E.R] Y'} {g' : Y' →ₗ[E.R] Z'}
    {u : X →ₗ[E.R] X'} {v : Y →ₗ[E.R] Y'} {w : Z →ₗ[E.R] Z'}
    (left : ∀ x, v (f x) = f' (u x)) (right : ∀ y, w (g y) = g' (v y))
    (row : SES f' g') (su : Surjective u) :
    TailRow u.ker v.ker w.ker f g where
  left := by
    intro x
    rw [LinearMap.mem_ker,left,(map_eq_zero_iff f' row.inj), LinearMap.mem_ker]
  right := by
    intro y
    rw [LinearMap.mem_ker,LinearMap.mem_ker,right]
    intro h
    rw [h,map_zero]
  middle := by
    intro y
    rw [LinearMap.mem_ker,right,row.ex]
    rintro ⟨x,e⟩
    obtain ⟨x,rfl⟩ := su x
    exact ⟨x, by rw [LinearMap.mem_ker,map_sub,left,e,sub_self]⟩

namespace Belfry

variable {B : Spools E.R D} {e : ℝ →+o D} {M N P : Coef}

theorem sMap_short (hs : 0 ≤ s) (le : s ≤ t) (f : M →+ N) (x) :
    ((B.F N).winShort e d hs le).cycles 0 (B.sMap f _ d x) =
      B.sMap f _ d (((B.F M).winShort e d hs le).cycles 0 x) := by
  refine Subtype.ext ?_
  change ((B.F N).winShort e d hs le).f ((B.slot f _ d).f x.val) =
    (B.slot f _ d).f (((B.F M).winShort e d hs le).f x.val)
  obtain ⟨y,eq⟩ := (B.F M).rf_surj _ _ x.val
  rw [← eq, B.slot_rf, winShort,winShort,To.map_rf,To.map_rf,B.slot_rf]

theorem row {good : D → Prop} (v : B.Vertical) (h : ∀ M, Horizon (B.F M) e good)
    (hd : good d) (ht : 0 ≤ t) (f : M →+ N) (g : N →+ P)
    (inj : Injective f) (ex : Exact f g) (sj : Surjective g) (s) :
    TailRow (dusk (B.F M) e ht d s) (dusk (B.F N) e ht d s) (dusk (B.F P) e ht d s)
      (B.sMap f _ d) (B.sMap g _ d) := by
  have hr := le_min (le_max_right s 0) ht
  have le := min_le_right (max s 0) t
  simp only [dusk_ker ht hr le rfl]
  exact TailRow.of_ker (sMap_short hr le f) (sMap_short hr le g)
    (sheets v h hd hr f g inj ex sj) ((h M).ses hd hr le).surj
