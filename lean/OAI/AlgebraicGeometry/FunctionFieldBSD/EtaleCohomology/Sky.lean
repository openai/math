module

public import OAI.NumberTheory.Transcendence.Geo.Topos.SkySplit
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.Field
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.Coinvar

import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.Frob

/-!
# Sky-split partitions

On the geometric stalk of a sky sheaf over a field, probe a germ
by following a path from the chosen point and then evaluating the
raw representative there. All paths needed can be taken in the
form: Galois element σ followed by one of a fixed family of paths.

Over a finite field, we can thus partition the sky stalk into any m
pieces permuted by Frobenius: use masks on σ according to degree mod m.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sky

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Site OAI.NumberTheory.Transcendence.MumfordTate.H.AJ.Edge

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]

variable (A : AbSh (site k))

local notation "b" => OAI.NumberTheory.Transcendence.MumfordTate.H.AJ.Edge.pt k Ω
local notation "M" => A.sky.stalk b

private def probe (p) (σ : Gal(Ω/k)) : M →+ A.stalk p :=
  G.extractAddHom.comp (((path Ω p).comp (gen σ)).actAdd A.sky.sheets)

private lemma probe_act (p) (σ τ : Gal(Ω/k)) (x : M) :
    probe A p σ ((gen τ).act A.sky.sheets x) = probe A p (σ * τ) x := by
  simp [probe, gen_mul, Gen.comp_act]

private lemma probe_germ (p) (σ : Gal(Ω/k)) {U}
    (s : (site k).Fam (fun p => A.stalk p) U) (u) :
    probe A p σ (G.germ s u) = s p (((path Ω p).comp (gen σ)).on u) := by
  have h := ((path Ω p).comp (gen σ)).act_good (G.good_germ s) u
  exact (congrArg G.extract h).trans (G.extract_germ ..)

private lemma probe_ext [Algebra.IsAlgebraic k Ω] (x y : M)
    (h : ∀ p σ, probe A p σ x = probe A p σ y) : x = y := by
  change G _ _ at x y
  induction x, y using G.inductionOn₂ with
  | _ U s t u =>
    rw [G.germ_eq]
    obtain ⟨L,_,_,_,_,v,i,rfl⟩ := Gen.chart_refine u
    refine ⟨_,v,i,rfl,fun p w => ?_⟩
    obtain ⟨w,rfl⟩ := path_surj (Ω := Ω) w
    obtain ⟨σ,rfl⟩ := Gen.transitive v w
    have e := h p σ
    rwa [probe_germ, probe_germ, Gen.nat, Gen.comp_on] at e

private lemma probe_exists [PerfectField k]
    (g : Gal(Ω/k) → ∀ p, A.stalk p)
    {S : Set Gal(Ω/k)} (hS : S ∈ nhds 1)
    (h : ∀ σ τ, σ⁻¹ * τ ∈ S → g σ = g τ) :
    ∃ x : M, ∀ p σ, probe A p σ x = g σ p := by
  classical
  obtain ⟨L,_,fix⟩ := (krullTopology_mem_nhds_one_iff ..).mp hS
  let u := Gen.mark L.val
  let f p σ := ((path Ω p).comp (gen σ)).on u
  have hf (p) (σ τ : Gal(Ω/k)) (eq : f p σ = f p τ) : g σ p = g τ p := by
    have eq' : (gen σ).on u = (gen τ).on u :=
      (all_iso (path Ω p) _).injective eq
    have e : (gen (σ⁻¹ * τ)).on u = u := by
      rw [gen_mul, Gen.comp_on, ← eq', ← Gen.comp_on, ← gen_mul,
        inv_mul_cancel, gen_one, Gen.id_on]
    dsimp only [u] at e
    rw [Gen.gen_mark] at e
    exact congrFun (h σ τ (fix ((L.mem_fixingSubgroup_iff _).mpr fun x hx =>
      DFunLike.congr_fun (Gen.mark_injective e) (⟨x,hx⟩ : L)))) p
  refine ⟨G.germ (fun p t => g (Function.invFun (f p) t) p) u, fun p σ => ?_⟩
  rw [probe_germ]
  exact hf _ _ _ Function.apply_invFun_apply

variable [Finite k] [Algebra.IsAlgebraic k Ω]
variable (F : Gal(Ω/k)) (hf : (∀ x, F x = x ^ Nat.card k) ∨ (∀ x, F x ^ Nat.card k = x))
include hf

private lemma sky_partition (m : ℕ) [NeZero m] :
    Nonempty (Coinvar.Partition ((gen F).actAdd A.sky.sheets) m) := by
  obtain ⟨s,lc,add,one⟩ := FiniteFrob.shift F hf m
  have hs : s 1 = 0 := by simpa using (add 1 1).symm
  have cut (i : ZMod m) (x : M) : ∃ y, ∀ p σ,
      probe A p σ y = if s σ = i then probe A p σ x else 0 := by
    have hx := (Gen.lc A.sky.sheets x).isOpen_fiber x
    refine probe_exists A (fun σ p => if s σ = i then probe A p σ x else 0)
      (((lc.isOpen_fiber 0).inter hx).mem_nhds
        ⟨hs,show (gen 1).act A.sky.sheets x = x from by rw [gen_one, Gen.id_act]⟩) ?_
    intro σ τ h
    have e : s (σ⁻¹ * τ) = 0 := h.1
    have g : (gen (σ⁻¹ * τ)).act A.sky.sheets x = x := h.2
    funext p
    rw [← mul_inv_cancel_left σ τ, add, e, add_zero, ← probe_act, g]
  choose P e using cut
  let p (i) : AddMonoid.End M :=
    { toFun := P i
      map_zero' := probe_ext A _ _ fun _ _ => by rw [e, map_zero, ite_self]
      map_add' := fun _ _ => probe_ext A _ _ fun _ _ => by rw [map_add,e,e,e,map_add]; split <;> simp }
  refine ⟨⟨p, (fun x => probe_ext A _ _ fun z σ => ?_), (fun i x => probe_ext A _ _ fun z σ => ?_)⟩⟩
  · rw [map_sum]
    change ∑ i, probe A z σ (P i x) = _
    simp [e]
  · change probe A z σ ((gen F).act A.sky.sheets (P (i+1) x)) =
      probe A z σ (P i ((gen F).act A.sky.sheets x))
    simp only [probe_act, e, add, one, add_left_inj]

public lemma partition (sky : A.SkySplit) (m : ℕ) [NeZero m] :
    Nonempty (Coinvar.Partition ((gen F).actAdd A.sheets) m) := by
  obtain ⟨P⟩ := sky_partition A F hf m
  obtain ⟨r,h⟩ := sky
  exact ⟨P.retract _ (r.app _) (A.coact.app _)
    (fun x => ((gen F).act_map r.map x).symm)
    (fun x => ((gen F).act_map A.coact.map x).symm)
    (fun x => congrArg (fun g => g.app b x) h)⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Sky
