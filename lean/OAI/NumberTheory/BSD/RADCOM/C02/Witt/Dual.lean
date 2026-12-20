module

public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Cell

set_option autoImplicit false

noncomputable section
@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Witt

open OAI.NumberTheory.RankCircuits

open Length

variable {p : Nat.Primes}
  {M : Type*} [AddCommGroup M] [Module (Ainf p) M]
  {L U B : Submodule (Ainf p) M} {x : M} {a b : ℝ} {k : ℕ}

/-- The fixed lower submodule contains the rectangle multiples of the ambient.
All extension problems will require vanishing there. Precision k+1 positive. -/
structure BoundCell (B : Submodule (Ainf p) M) (k : ℕ) (a : ℝ) : Prop where
  attain : Attain p a
  depth (x : M) : theta p a • x ∈ B
  digit (x : M) : (p.val : Ainf p) ^ (k + 1) • x ∈ B

namespace BoundCell

lemma factor {N T : Type*}
    [AddCommGroup N] [Module (Ainf p) N] [AddCommGroup T] [Module (Ainf p) T]
    (f : M →ₗ[Ainf p] N) (g : M →ₗ[Ainf p] T)
    (hf : Function.Surjective f) (hk : ∀ x, f x = 0 → g x = 0) :
    ∃ h : N →ₗ[Ainf p] T, ∀ x, h (f x) = g x := by
  let e := f.quotKerEquivOfSurjective hf
  refine ⟨((LinearMap.ker f).liftQ g (fun x => hk x)).comp e.symm.toLinearMap, fun x => ?_⟩
  have e' : f x = e ((LinearMap.ker f).mkQ x) := rfl
  rw [LinearMap.comp_apply, e', LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

private lemma extend_gen {T : Type*} [AddCommGroup T] [Module (Ainf p) T]
    (h : Basic L U b x) (f : L →ₗ[Ainf p] T) (y : T)
    (hc : ∀ r : Ainf p, ∀ hr : r • x ∈ L, f ⟨r • x,hr⟩ = r • y) :
    ∃ g : U →ₗ[Ainf p] T, (∀ z : L, g ⟨z,h.le z.property⟩ = f z) ∧ g ⟨x,h.mem⟩ = y := by
  let i := (Submodule.inclusion h.le).coprod (LinearMap.toSpanSingleton _ _ ⟨x,h.mem⟩)
  let j := f.coprod (LinearMap.toSpanSingleton _ _ y)
  have hi : Function.Surjective i := by
    intro z
    obtain ⟨r,hr⟩ := h.gen z.property
    exact ⟨(⟨_,hr⟩,r), Subtype.ext (sub_add_cancel ..)⟩
  have hk : ∀ z, i z = 0 → j z = 0 := by
    rintro ⟨z,r⟩ he
    have h0 : (z : M) + r • x = 0 := congrArg Subtype.val he
    have hr : r • x ∈ L := mem_of_sub (y := -(z : M))
      (by rw [sub_neg_eq_add, add_comm, h0]; exact L.zero_mem) (L.neg_mem z.property)
    change f z + r • y = 0
    rw [← hc r hr, ← map_add, show z + (⟨_,hr⟩ : L) = 0 from Subtype.ext h0, map_zero]
  obtain ⟨g,hg⟩ := factor i j hi hk
  refine ⟨g,fun z => ?_, ?_⟩
  · change g (Submodule.inclusion h.le z) = _
    simpa [i,j] using hg (z,0)
  · simpa [i,j] using hg (0,1)

lemma layer_le (bd : BoundCell B k a) (hb : B ≤ L) (h : Layer True L U b) : b ≤ a :=
  h.lower bd.attain (fun x _ => hb (bd.depth x))

private lemma extend_step (bd : BoundCell B k a) (hle : B ≤ L)
    (h : Layer True L U b)
    (f : L →ₗ[Ainf p] Cell p (k + 1) a) (hf : ∀ z : L, (z : M) ∈ B → f z = 0) :
    ∃ g : U →ₗ[Ainf p] Cell p (k + 1) a, ∀ z : L, g ⟨z,h.le z.property⟩ = f z := by
  have hba := bd.layer_le hle h
  obtain ⟨hb,x,hx⟩ := h.basic trivial
  let u : L := ⟨_,hx.p_mem⟩
  let v : L := ⟨_,hx.theta_mem hb⟩
  have hu : (p.val : Ainf p) ^ k • f u = 0 := by
    rw [← map_smul]
    apply hf
    change _ • ((p.val : Ainf p) • x) ∈ B
    rw [← mul_smul, ← pow_succ]
    exact bd.digit x
  have hv : theta p (a - b) • f v = 0 := by
    rw [← map_smul]
    apply hf
    change theta p (a - b) • theta p b • x ∈ B
    rw [← mul_smul]
    exact smul_mem_of_dvd (bd.attain.assoc_sub hb hba).dvd (bd.depth x)
  have he : (p.val : Ainf p) • f v = theta p b • f u := by
    rw [← map_smul, ← map_smul]
    exact congrArg f (Subtype.ext (smul_comm _ _ x))
  obtain ⟨y,hyu,hyv⟩ := cell_solve bd.attain hb hba hu hv he
  have hc : ∀ r : Ainf p, ∀ hr : r • x ∈ L, f ⟨r • x,hr⟩ = r • y := by
    intro r hr
    obtain ⟨s,t,rfl⟩ := hb.deep_factor_one ((hx.ann _).mp hr)
    have eq : (⟨_,hr⟩ : L) = s • v + t • u := by
      apply Subtype.ext
      change (s * theta p b + t * (p.val : Ainf p)) • x = _
      rw [add_smul, mul_smul, mul_smul]
      rfl
    rw [eq, map_add, map_smul, map_smul, ← hyv, ← hyu, add_smul, mul_smul, mul_smul]
  obtain ⟨g,hg,_⟩ := extend_gen hx f y hc
  exact ⟨g,hg⟩

private lemma extend_chain (bd : BoundCell B k a) (hle : B ≤ L) (h : Chain True L U b)
    (f : L →ₗ[Ainf p] Cell p (k + 1) a) (hf : ∀ z : L, (z : M) ∈ B → f z = 0) :
    ∃ g : U →ₗ[Ainf p] Cell p (k + 1) a, ∀ z : L, g ⟨z,h.le z.property⟩ = f z := by
  induction h with
  | refl => exact ⟨f,fun _ => rfl⟩
  | @step V U _ _ hv h ih =>
    obtain ⟨g,hg⟩ := ih
    have hg' : ∀ z : V, (z : M) ∈ B → g z = 0 :=
      fun z hz => (hg ⟨z,hle hz⟩).trans (hf _ hz)
    obtain ⟨g',hg'⟩ := bd.extend_step (hle.trans hv.le) h g hg'
    exact ⟨g',fun z => (hg' _).trans (hg z)⟩

lemma extend (bd : BoundCell B k a) (hle : B ≤ L) (h : Tight L ⊤)
    (f : L →ₗ[Ainf p] Cell p (k + 1) a) (hf : ∀ z : L, (z : M) ∈ B → f z = 0) :
    ∃ g : M →ₗ[Ainf p] Cell p (k + 1) a, ∀ z : L, g z = f z := by
  obtain ⟨g,hg⟩ := bd.extend_chain hle h.len_spec f hf
  exact ⟨g.comp (LinearMap.id.codRestrict ⊤ (fun _ => trivial)), hg⟩

/-- A single equation detecting the bottom of a basic layer. -/
lemma one (bd : BoundCell B k a) (hle : B ≤ L) (h : Layer True L U b) (hu : Tight U ⊤) :
    ∃ g : M →ₗ[Ainf p] Cell p (k + 1) a, ∀ z ∈ U, (g z = 0 ↔ z ∈ L) := by
  obtain ⟨hb,x,hx⟩ := h.basic trivial
  obtain ⟨y,hy⟩ := cell_layer k bd.attain hb (bd.layer_le hle h)
  obtain ⟨f,hf,hfx⟩ := extend_gen hx 0 y (fun r hr => ((hy r).mpr ((hx.ann r).mp hr)).symm)
  obtain ⟨g,hg⟩ := bd.extend (hle.trans h.le) hu f (fun z hz => hf ⟨z,hle hz⟩)
  have hgL : ∀ z ∈ L, g z = 0 :=
    fun z hz => (hg ⟨z,h.le hz⟩).trans (hf ⟨z,hz⟩)
  have hgx : g x = y := (hg ⟨x,hx.mem⟩).trans hfx
  refine ⟨g, fun z hz => ⟨fun h0 => ?_, hgL z⟩⟩
  obtain ⟨r,hr⟩ := hx.gen hz
  have := hgL _ hr
  rw [map_sub, map_smul, hgx, h0, zero_sub, neg_eq_zero, hy, ← hx.ann] at this
  exact mem_of_sub hr this

/-- Finite set of defining equations at fixed precision and depth. -/
lemma equations (bd : BoundCell B k a) (hb : Tight B ⊤) :
    ∃ fs : List (M →ₗ[Ainf p] Cell p (k + 1) a), ∀ z, (∀ f ∈ fs, f z = 0) ↔ z ∈ B := by
  suffices ∀ {U : Submodule (Ainf p) M} {b : ℝ}, Chain True B U b → Tight U ⊤ →
      ∃ fs : List (M →ₗ[Ainf p] Cell p (k + 1) a),
        ∀ z ∈ U, (∀ f ∈ fs, f z = 0) ↔ z ∈ B by
    obtain ⟨fs,hfs⟩ := this hb.len_spec (.refl _)
    exact ⟨fs,fun z => hfs z trivial⟩
  intro U b h
  induction h with
  | refl => exact fun _ => ⟨[],fun z hz => by simp [hz]⟩
  | step h i ih =>
    intro hu
    obtain ⟨fs,hfs⟩ := ih (i.chain.tight.trans hu)
    obtain ⟨g,hg⟩ := bd.one h.le i hu
    refine ⟨g :: fs, fun z hz => ?_⟩
    simp only [List.mem_cons, forall_eq_or_imp, hg z hz]
    exact ⟨fun h => (hfs z h.1).mp h.2, fun hz => ⟨h.le hz, (hfs z (h.le hz)).mpr hz⟩⟩

/-! ### Factoring a consequence of finitely many tests -/

variable {ι : Type*} [Fintype ι]

lemma pi_tight (k : ℕ) (ha : Attain p a) :
    Tight (⊥ : Submodule (Ainf p) (ι → Cell p k a)) ⊤ := by
  classical
  let f (i : ι) : (ι → Cell p k a) →ₗ[Ainf p] Cell p k a := LinearMap.proj i
  have ho : ∀ i y, ∃ x, y - f i x ∈ (⊥ : Submodule (Ainf p) _) ∧
      ∀ j, j ≠ i → f j x ∈ (⊥ : Submodule (Ainf p) _) := by
    intro i y
    exact ⟨Pi.single i y, by simp [f], fun j h => by simp [f,h]⟩
  have h := (Chain.independent f (fun _ => (cell_tight (k := k) ha).len_spec) ho).tight
  have e : (⨅ i, Submodule.comap (f i) ⊥) = ⊥ := by
    refine bot_unique (fun x hx => Submodule.mem_bot _ |>.mpr ?_)
    exact funext fun i => (Submodule.mem_iInf _).mp hx i
  rwa [e] at h

lemma pi_row (g : (ι → Cell p k a) →ₗ[Ainf p] Cell p k a) :
    ∃ c : ι → Ainf p, ∀ x, g x = ∑ i, c i • x i := by
  classical
  let e := LinearMap.single (Ainf p) (fun _ : ι => Cell p k a)
  choose c hc using fun i => cell_surj (g (e i (cell p k a 1)))
  have h (i : ι) (x : Cell p k a) : g (e i x) = c i • x := by
    obtain ⟨y,rfl⟩ := cell_surj x
    conv_lhs => rw [← mul_one y, cell_mul, map_smul, map_smul, ← hc]
    rw [← cell_mul, mul_comm, cell_mul]
  refine ⟨c,fun x => ?_⟩
  have hsum : ∑ i, e i (x i) = x := Finset.univ_sum_single x
  exact (congrArg g hsum).symm.trans (by simp only [map_sum,h])

/-- Linear combination realizing the implication. -/
lemma combination [Module.Finite (Ainf p) M] (ha : Attain p a)
    (tests : ι → (M →ₗ[Ainf p] Cell p (k + 1) a)) (g : M →ₗ[Ainf p] Cell p (k + 1) a)
    (h : ∀ x, (∀ i, tests i x = 0) → g x = 0) :
    ∃ c : ι → Ainf p, ∀ x, g x = ∑ i, c i • tests i x := by
  let f := LinearMap.pi tests
  have hb : BoundCell (⊥ : Submodule (Ainf p) (ι → Cell p (k + 1) a)) k a :=
    ⟨ha, fun _ => funext fun _ => cell_kill_theta ha _, fun _ => funext fun _ => cell_kill_p _⟩
  have ht : Tight (LinearMap.range f) ⊤ := by
    refine (pi_tight _ ha).upper bot_le le_top ?_
    rw [LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map _
  obtain ⟨g',hg'⟩ := factor f.rangeRestrict g
    (LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict f))
    (fun x hx => h x (congrFun (congrArg Subtype.val hx)))
  obtain ⟨g'',hg''⟩ := hb.extend bot_le ht g'
    (fun z hz => by rw [show z = 0 from Subtype.ext hz, map_zero])
  obtain ⟨c,hc⟩ := pi_row g''
  refine ⟨c,fun x => ?_⟩
  rw [← hg', ← hg'']
  exact hc (f x)

end BoundCell
end OAI.NumberTheory.BSD.RADCOM.Witt
