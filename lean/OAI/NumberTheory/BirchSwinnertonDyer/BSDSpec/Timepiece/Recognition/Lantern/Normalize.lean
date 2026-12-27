module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern.Forcing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern.Spectrum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern.Params

/-!
# Normalization and reduction to the residue field

We finish the Frobenius part of Recognition, reducing to normalized
systems over the residue field. This includes the faithfully flat descent
of solutions after normalization, with no reducedness assumption on input.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern

open Filter Function
open scoped LaurentSeries
open BSD BSD.P3 BSD.P3.Timepiece BSD.Common.Hodge
open WeilGroup Cyc Hub

variable {p : Nat.Primes} {W : Subgroup (WeilGroup p)} {g f : WeilGroup p}
  {H K U : Level p} {σ : J p}
  {R S A : Type*} [CommRing R] [CommRing S] [CommRing A]

  {D : Board W R} {D' : Board W S} {u : R →+* S} {s : Script p R}

theorem anchor_cross (hw : Admits W) {m : ℕ} (h : Stable H (anchor p^m)) :
    Cross W (anchor p^m) H H := by
  have c := hw.cross_pow m H; rwa [h.turn] at c

theorem one_period (hw : Admits W) {m : ℕ} (pos : 0 < m)
    (h : Stable H (anchor p^m))
    (v : mv D (anchor p^m) H H (T R) = T R ^ ((p : ℕ)^m)) :
    ∀ᶠ n in periods, Pure D H n := by
  have pwr (i : ℕ) : mv D (anchor p^(m*i)) H H (T R) = T R^((p : ℕ)^(m*i)) := by
    induction i with
    | zero => rw [Nat.mul_zero,pow_zero,pow_zero,pow_one]; exact D.id_actual ..
    | succ i ih =>
      have hi : Stable H (anchor p ^ (m*i)) := by rw [pow_mul]; exact h.pow i
      rw [Nat.mul_succ,pow_add, mul D (anchor_cross hw hi) (anchor_cross hw h),v,
        map_pow,ih,← pow_mul,pow_add]
  filter_upwards [eventually_central H (anchor p), eventually_dvd pos] with n hc hn
  refine ⟨hc,anchor_cross hw hc.stable,?_⟩
  obtain ⟨i,rfl⟩ := hn; exact pwr i

/-- Change of parameter. e sends the new abstract T to its expression
in the old coordinates. Installing the new parameters in the diagram
yields a new (isomorphic) board. -/
structure Iso (old new : Board W R) (e : Level p → R⸨X⸩ ≃+* R⸨X⸩) : Prop where
  subst (H : Level p) : Substitution 1 (e H).toRingHom
  intertwine {g : _} {H K : _} : Cross W g H K → ∀ x,
    e K (mv new g H K x) = mv old g H K (e H x)

theorem change (hw : Admits W) (D : Board W R)
    (e : Level p → R⸨X⸩ ≃+* R⸨X⸩) (he : ∀ H, Substitution 1 (e H).toRingHom) :
    ∃ B, Iso D B e := by
  let φ g H K := (e K).symm.toRingHom.comp ((mv D g H K).comp (e H).toRingHom)
  have comm g H K x : e K (φ g H K x) = mv D g H K (e H x) := RingEquiv.apply_symm_apply ..
  refine ⟨mkBoard φ ?_ ?_ ?_ ?_,⟨he,fun _ _ => comm ..⟩⟩
  · intro g H K hg
    simpa [φ] using (he K).symm.comp ((subst D hg).comp (he H))
  · intro g H K f U hg hf x
    apply (e U).injective
    rw [comm,comm,comm,mul D hf hg]
  · intro σ H hm x
    apply (e H).injective
    rw [comm]
    exact D.trivial hm _
  · intro H K hk σ hm gen b hb
    have ss := subst_stable D hw ((under_step hk).stable hm)
    have ex : Exact (b+1) (e K (φ σ.val K K (T R) - T R)) := by
      rw [map_sub,comm]
      exact ss.difference (D.breaks hk hm gen hb) (he K).leading
    simpa using (he K).symm.exact ex

namespace Iso
variable {B : Board W R} {e : Level p → R⸨X⸩ ≃+* R⸨X⸩}

theorem symm (h : Iso D B e) : Iso B D (fun H => (e H).symm) := by
  refine ⟨fun H => (h.subst H).symm, ?_⟩
  intro g H K hg x
  apply (e K).injective
  rw [h.intertwine hg]; simp

theorem move (h : Iso D B e) (sol : Solution B s) :
    Solution D (fun H => (e H).toRingHom.comp (s H)) := by
  refine ⟨?_, ?_⟩
  · intro H n x hx
    simpa using (h.subst H).shift (sol.bound x hx)
  · intro g H K hg x y eq
    exact (h.intertwine hg _).symm.trans (congrArg _ (sol.law hg x y eq))

theorem solved (h : Iso D B e) (sol : Solved B) : Solved D := by
  obtain ⟨s,hs,un⟩ := sol
  refine ⟨_,h.move hs,fun t ht => ?_⟩
  rw [← un _ (h.symm.move ht)]
  exact funext fun H => RingHom.ext fun x => (RingEquiv.apply_symm_apply ..).symm

end Iso

/-- Normalizable without extending coefficients. -/
def Ready (D : Board W R) :=
  ∀ H, ∃ x : R⸨X⸩, Exact 1 x ∧
    ∃ m : ℕ, 0 < m ∧ Stable H (anchor p^m) ∧
      mv D (anchor p^m) H H x = x ^ ((p : ℕ)^m)

theorem Ready.map (hw : Admits W) (ready : Ready D) (push : Push u D D') :
    Ready D' := by
  intro H
  obtain ⟨x,hx,m,pos,st,e⟩ := ready H
  exact ⟨_,hx.send u,m,pos,st, by rw [← push (anchor_cross hw st),e,map_pow]⟩

theorem by_ready (hw : Admits W) (base : AtPoints W)
    [CharP R p] (k : k0 p →+* R) (ready : Ready D) :
    Solved D := by
  choose x hx hperiod using ready
  choose e he ex using (fun H => (hx H).parameter)
  obtain ⟨B,iso⟩ := change hw D e he
  refine iso.solved (by_points hw base ?_ k)
  intro H
  obtain ⟨m,pos,st,v⟩ := hperiod H
  apply one_period hw pos st
  apply (e H).injective
  rw [iso.intertwine (anchor_cross hw st),map_pow,ex,v]

open Module
open scoped TensorProduct

theorem by_ff (hw : Admits W) (base : AtPoints W)
    [Algebra R S] [FaithfullyFlat R S] [CharP S p]
    (k : k0 p →+* S) (push1 : Push (algebraMap R S) D D')
    (ready : Ready D') :
    Solved D := by
  apply (solved_pull (FaithfulSMul.algebraMap_injective R S) push1 ?_).mpr
    (by_ready hw base k ready)
  have : CharP (S ⊗[R] S) p :=
    charP_of_injective_ringHom (FaithfulSMul.algebraMap_injective S _) p
  let l : S →ₐ[R] S ⊗[R] S := Algebra.TensorProduct.includeLeft
  let r : S →ₐ[R] S ⊗[R] S := Algebra.TensorProduct.includeRight
  obtain ⟨B,pushed⟩ := push hw (algebraMap R (S ⊗[R] S)) D
  have compat (f : S →ₐ[R] S ⊗[R] S) : Push f.toRingHom D' B := by
    apply push1.triangle
    rw [show f.toRingHom.comp _ = algebraMap R _ from RingHom.ext f.commutes]
    exact pushed
  have sol := by_ready hw base (l.toRingHom.comp k) (ready.map hw (compat l))
  intro t ht H x n
  have eq := ExistsUnique.unique sol ((compat l).solution ht) ((compat r).solution ht)
  apply ff_eq
  exact congrArg (fun z => z.coeff n) (DFunLike.congr_fun (congrFun eq H) x)

theorem reduction (hw : Admits W) (supply : Supply p) (base : AtPoints W)
    [Nontrivial R] [CharP R p] (D : Board W R) :
    Solved D := by
  -- Choose one return period per level.
  choose m pos central using fun H => (eventually_pos.and (eventually_central H (anchor p))).exists
  have st H := (central H).stable
  have c H := anchor_cross hw (st H)
  -- Parameter equations over one extension. Adjoin constants too.
  obtain ⟨S,_,_,_,k,good⟩ := params_extend p (k0 p)
    (fun H => (p : ℕ)^m H) _
    (fun H => one_lt_pow₀ p.2.one_lt (pos H).ne')
    (fun H => (subst_period D (c H) (st H)).leading)
  have : CharP S p := charP_of_injective_ringHom (FaithfulSMul.algebraMap_injective R S) p
  obtain ⟨D',pushed⟩ := push hw (algebraMap R S) D
  -- Suffices to show normalizability after push.
  apply by_ff hw base k pushed
  intro H
  obtain ⟨x,hx⟩ := good H
  rw [pushed.param (c H)] at hx
  refine ⟨x,hx.parameter,m H,pos H,st H,?_⟩
  apply hx.solve p _ (subst_period D' (c H) (st H))
  simpa only [deg_anchor_pow,neg_neg,Int.toNat_natCast] using forced hw D' supply (c H) x

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern
