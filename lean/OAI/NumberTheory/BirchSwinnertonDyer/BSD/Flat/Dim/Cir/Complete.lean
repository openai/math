module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cir.Simple

/-!
# Completing a key

Given tests on worlds with keys, we may add fake worlds. Record the
vector of tested bits exactly; carry out the same tests on the completion.
This is now a test-certified worldspace, provided passing fake key
observations are always valid key codes.

When tested bits were determined by key even for fakes, this gives a
completed *set* of keys (no multiplicity).
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cir

open scoped Classical

variable {Ω K : Type} [View K] [Fintype K] {c d : ℕ}
variable (s : TestsOn Ω) (key : Ω → K)

private def panel (f : Fake Ω) (i : s.T) (j : Fin 3) := f (s.sig i j)

private abbrev Worlds :=
  {p : K × (s.T → Fin 3 → Bool) //
    ∃ f, s.pass f ∧ f.Sees key p.1 ∧ panel s f = p.2}

private theorem count_worlds [DecidableEq K]
    (l : s.size ≤ c)
    (valid : ∀ f, s.pass f → ∃ k, f.Sees key k)
    (bound : Fintype.card (Worlds s key) ≤ 2^c) :
    Easy c (fun k => ∑ z : Worlds s key, if z.1.1 = k then 1 else 0) := by
  refine Simple.count bound Subtype.val Subtype.val_injective _ ?_
  choose r pass sees e using fun w : Worlds s key => w.property
  let t : TestsOn (Worlds s key) :=
    { T := s.T, sig := fun i j w => w.1.2 i j }
  refine ⟨t,l,?_⟩
  intro f hf
  let g : Fake Ω :=
    { bit := fun a => f (fun w => r w a)
      bit_const := fun b => by simp }
  have bits w i j : r w (s.sig i j) = w.1.2 i j := congrFun (congrFun (e w) i) j
  have bit i j : g (s.sig i j) = f (t.sig i j) :=
    congrArg f.bit (funext (fun w => bits w i j))
  have gp : s.pass g := by
    intro i
    obtain ⟨w,a⟩ := hf i
    obtain ⟨ω,b⟩ := pass w i
    exact ⟨ω,fun j => (bit i j).trans ((a j).trans ((bits w i j).symm.trans (b j)))⟩
  obtain ⟨k,hk⟩ := valid g gp
  have left : f.Sees (fun w => w.1.1) k := fun u hu =>
    (congrArg f.bit (funext (fun w => (sees w u hu).symm))).trans (hk u hu)
  have right : f.Sees (fun w => w.1.2) (panel s g) := by
    simp only [Fake.sees_pi, Fake.sees_bool]
    exact fun i j => (bit i j).symm
  refine ⟨⟨⟨(k,panel s g),g,gp,hk,rfl⟩,(Fake.sees_prod ..).mpr ⟨left,right⟩,left⟩,?_⟩
  rintro w ⟨hw,-⟩ i j
  exact ((hw.map Wired.id.snd).app i).app j id rfl

theorem completeTests {P : Fake Ω → Prop} {V : Fake Ω → Ω → Prop}
    [DecidableEq K] (h : Tests c P V)
    (key : Ω → K) (valid : ∀ f : Fake Ω, P f → ∃ k, f.Sees key k)
    (bound : Fintype.card K ≤ 2^d) :
    ∃ (Z : Type) (_ : Fintype Z) (out : Z → K),
      Easy (3*c+d) (fun k ↦ ∑ z, if out z = k then 1 else 0) ∧
      ∃ ofAct : Ω → Z, (∀ ω, out (ofAct ω) = key ω) ∧
        ∀ z, ∃ f : Fake Ω, P f ∧ f.Sees key (out z) ∧
          ∀ ω, key ω = out z → V f ω → ofAct ω = z := by
  obtain ⟨s,l,g⟩ := h
  have n : Fintype.card (Worlds s key) ≤ 2^(3*c+d) := by
    refine le_trans (Fintype.card_le_of_injective _ Subtype.val_injective) ?_
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
      ← pow_mul, pow_add, mul_comm _ (2^d)]
    exact Nat.mul_le_mul bound (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ l))
  let actual ω : Worlds s key :=
    ⟨(key ω,panel s (.trueAt ω)),.trueAt ω,s.actual ω,by simp,rfl⟩
  refine ⟨_,_,_,count_worlds s key (by omega) (fun f hf => valid f (g _ hf).1) n,actual,
    fun _ => rfl,?_⟩
  rintro ⟨⟨k,b⟩,f,hf,hk,e⟩
  obtain ⟨p,a⟩ := g f hf
  refine ⟨f,p,hk,?_⟩
  intro ω k v
  have eq : panel s (.trueAt ω) = panel s f := funext fun i => funext fun j => (a ω v i j).symm
  exact Subtype.ext (Prod.ext k (eq.trans e))

theorem completeChecks {P : Fake Ω → Fake Ω → Prop} {key : Ω → K}
    (h : Checks c P (fun f g ↦ f.Same g key))
    (valid : ∀ f : Fake Ω, P f f → ∃ k, f.Sees key k)
    (bound : Fintype.card K ≤ 2^d) :
    ∃ (ok : K → Bool) (rep : {k // ok k} → Fake Ω),
      Easy (max c d) (fun k ↦ if ok k then 1 else 0) ∧
      (∀ ω, ok (key ω)) ∧
      (∀ k, (rep k).Sees key k.val) ∧
      (∀ k l, P (rep k) (rep l)) ∧
      (∀ k ω, P (rep k) (.trueAt ω)) := by
  obtain ⟨s,l,h⟩ := h
  let W := Worlds s key
  let root (w : W) := w.1.1
  have inj : Function.Injective root := by
    rintro ⟨⟨x,a⟩,f,hf,hx,e⟩ ⟨⟨_,b⟩,g,hg,hy,d⟩ rfl
    have t := (h f g hf hg).2 (hx.same hy)
    have eq : panel s f = panel s g := funext fun i => funext fun j => t i j
    exact Subtype.ext (Prod.ext rfl (e.symm.trans (eq.trans d)))
  have n : Fintype.card W ≤ 2^max c d :=
    (Fintype.card_le_of_injective _ inj).trans
      (bound.trans (Nat.pow_le_pow_right (by decide) (le_max_right ..)))
  have count : Easy (max c d) (fun k => ∑ w : W, if root w = k then 1 else 0) :=
    count_worlds s key (l.trans (le_max_left ..)) (fun f hf => valid f (h f f hf hf).1) n
  let ok k := decide (k ∈ Set.range root)
  have rep (k : {k // ok k}) : ∃ f, s.pass f ∧ f.Sees key k.1 := by
    obtain ⟨k,hk⟩ := k
    simp only [ok,decide_eq_true_eq] at hk
    obtain ⟨w,rfl⟩ := hk
    obtain ⟨f,hf,hx,_⟩ := w.property
    exact ⟨f,hf,hx⟩
  choose r p k using rep
  refine ⟨ok,r,?_,?_,k,(fun i j => (h _ _ (p i) (p j)).1),
    fun i ω => (h _ _ (p i) (s.actual ω)).1⟩
  · convert count using 1
    funext a
    simp only [ok, decide_eq_true_eq]
    split
    · rename_i v
      obtain ⟨w,rfl⟩ := v
      rw [Finset.sum_eq_single w] <;> simp +contextual [inj.eq_iff]
    · rename_i v
      simp [show ∀ w, root w ≠ a from fun w e => v ⟨w,e⟩]
  · intro ω
    exact decide_eq_true ⟨⟨(key ω,panel s (.trueAt ω)),.trueAt ω,s.actual ω,by simp,rfl⟩,rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cir
