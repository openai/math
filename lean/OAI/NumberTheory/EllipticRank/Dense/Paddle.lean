module
public import OAI.NumberTheory.EllipticRank.Dense.Layout
public import OAI.NumberTheory.EllipticRank.Dense.Race
public import OAI.NumberTheory.EllipticRank.Dense.Turnstile
public import OAI.NumberTheory.EllipticRank.Dense.GridOps

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Dense Obj
set_option synthInstance.maxSize 4096

namespace Params
variable (z : Params)

@[internal] def depth : ℕˢ := ★[I := z.coords](Nat.log 2 (Nat.card I))

@[internal] def layouts : NSA.Obj := ★[I := z.coords,k := z.depth](Layout I k)

instance : Nonempty z.layouts := by
  have f : HFinite z.coords := by infer_instance
  have n : Nonempty z.coords := by
    have n := z.nonempty
    standardize with n
    apply Nonempty.map (Prod.mk n.some); rw [← Fintype.card_pos_iff]; simp [Arch,NumberField.Embeddings.card,Module.finrank_pos]
  standardize with f n
  exact Layout.exists_layout

def spot : z.layouts := Classical.ofNonempty

@[internal] def paddles : NSA.Obj :=
  HFin (z.depth+1) ×ᵢ fixed (Bool × Bool × Bool)

@[internal] def run (d : ℕˢ) (A : Hy Letter) : z.intGrid := ★[l := z.spot](l.run d A)

open scoped Matrix in
/-- Matrix from the menu (sector matchers and bit units). -/
@[internal] def paddle (i : z.paddles) : z.intGrid :=
  ★[l := z.spot,k := z.depth](
    let m := if (i.1:ℕ) = k then l.endMic i.2.1 else l.flipMic i.1 i.2.1 i.2.2.1
    if i.2.2.2 then m.matᵀ else m.mat)

lemma paddle_guard (i : z.paddles) : z.Scoped 0 (z.gloss (z.paddle i)) := by
  have f : HFinite z.coords := by infer_instance
  standardize with f
  let := @Fintype.ofFinite _ f
  dsimp only
  split
  · exact Mic.mat_guard' _
  · exact Mic.mat_guard _

instance : HFinite z.paddles := by standardize; infer_instance

lemma card_paddles : hcard z.paddles = (z.depth+1)*8 := by
  standardize
  simp [Nat.card_eq_fintype_card]

instance : SMul ℤˢ z.intGrid := ⟨fun x M => ★(x • M)⟩

open scoped Matrix

/-- Sector matcher. -/
@[internal] def wing (s r : Bool) : z.intGrid := ★[l := z.spot](
  if r then (l.endMic s).matᵀ else (l.endMic s).mat)

/-- Bit matrix unit. -/
@[internal] def finial (d : ℕˢ) (s a r : Bool) : z.intGrid := ★[l := z.spot](
  if r then (l.flipMic d s a).matᵀ else (l.flipMic d s a).mat)

lemma wing_eq (s r) : ∃ i, z.wing s r = z.paddle i := by
  standardize
  exact ⟨(⟨_,Nat.lt_succ_self _⟩,s,false,r), by simp⟩

lemma finial_eq {d : ℕˢ} (hd : d < z.depth) (s a r) : ∃ i, z.finial d s a r = z.paddle i := by
  standardize with hd
  push_cast
  exact ⟨(⟨_,Nat.lt_succ_of_lt hd⟩,s,a,r), by simp only [ite_eq_right hd.ne]⟩

@[internal] def flourish (M : z.intGrid) (s t : Bool) : Hy Letter :=
  ★[l := z.spot,f := z.finite](letI := @Fintype.ofFinite _ f; l.spanLetter M s t)

lemma flourish_span (M) :
    let f := fun s t => z.wing s false * z.run z.depth (z.flourish M s t) * z.wing t true
    (f false false + f false true) + (f true false + f true true) = M := by
  dsimp only
  have f := z.finite
  standardize with f
  let := @Fintype.ofFinite _ f
  exact Layout.span ..

lemma recovery {d} (hd : d < z.depth) (a b A) :
    let f := fun s t => z.finial d s a false * z.run d (hbit A s t) * z.finial d t b true
    (f false false + f false true) + (f true false + f true true) =
      if a = b then z.run (d+1) A else 0 := by
  dsimp only
  have f := z.finite
  split_ifs with h <;> standardize with f hd <;> let := @Fintype.ofFinite _ f
  · exact (Layout.recovery _ hd a b A).trans (ite_eq_left h)
  · exact (Layout.recovery _ hd a b A).trans (ite_eq_right h)

lemma run_add (d A B) : z.run d (A+B) = z.run d A + z.run d B := by
  standardize; exact Layout.run_add ..

lemma run_scale (d x A) : z.run d (scaleLetter x A) = x • z.run d A := by
  standardize; exact Layout.run_smul ..

lemma run_zero (A) : ∃ x : ℤˢ, z.run 0 A = x • z.wing false false := by
  standardize; exact ⟨_,Layout.run_zero ..⟩

end Params

variable {G : Scale} {κ : Sig G} {C : HX G κ} {X : C.Obj}

/-- Legal grid action. -/
structure Paddle (z : Params) (X : C.Obj) where
  act : z.intGrid → (X ⟶ₕ X)
  legal : Legal act
  one : act 1 = Hom.id _
  add (M N) : act (M+N) = act M + act N
  mul (M N) : act (M*N) = (act M).comp (act N)

attribute [legal] Paddle.legal
namespace Paddle
open scoped Classical
variable {z : Params} (p : Paddle z X)

lemma zero : p.act 0 = 0 := by
  have h := p.add 0 0
  rw [show (0:z.intGrid)+0=0 by standardize; simp] at h
  simpa using h.symm

/-- Grid action restricted to scalars. -/
def wheel : Turnstile X where
  act x := p.act (x • 1)
  legal := by legal
  one := by rw [← p.one]; congr 1; standardize; simp
  add a b := by rw [← p.add]; congr 1; standardize; rw [add_smul]
  mul a b := by
    rw [← p.mul]; congr 1
    have f := z.finite
    standardize with f
    let := @Fintype.ofFinite _ f
    rw [mul_smul,Matrix.smul_mul,Matrix.one_mul]

lemma wheel_nat (a : ℕˢ) : p.wheel.act a = p.act (a • 1) := by
  apply congrArg p.act
  standardize; rw [natCast_zsmul]

lemma scale (a : ℤˢ) (M) : p.act (a • M) = (p.wheel.act a).comp (p.act M) := by
  change _ = (p.act _).comp _
  rw [← p.mul]; congr 1
  have f := z.finite
  standardize with f
  let := @Fintype.ofFinite _ f
  rw [Matrix.smul_mul,Matrix.one_mul]

variable (U : X.Sub)

/-- Leakage map. -/
def strain (M : z.intGrid) : U.obj ⟶ₕ U.quo :=
  U.proj.comp ((p.act M).comp U.inc)

@[legal] lemma legal_strain : Legal (p.strain U) := by unfold strain; legal

/-- Stability under action of `M`. -/
def Stores (M : z.intGrid) : Prop := (p.act M).image U ≤ U

lemma stores_iff (M) : p.Stores U M ↔ p.strain U M = 0 := by
  rw [Stores,Hom.image_le_iff,strain]

  constructor
  · intro h; ext; simp; exact h (U.inc_mem _)
  · intro h x hx
    obtain ⟨x,rfl⟩ := Sub.exists_inc hx
    simpa using congrArg (fun f : U.obj ⟶ₕ U.quo => f x) h

lemma strain_add (M N) : p.strain U (M+N) = p.strain U M + p.strain U N := by
  ext; simp [strain,p.add]

lemma strain_zero : p.strain U 0 = 0 := by ext; simp [strain,p.zero]

lemma strain_scale (a : G.Integer) (M) :
    p.strain U ((a:ℤˢ) • M) = a • p.strain U M := by
  ext
  simp only [strain,p.scale,p.wheel.small,Hom.comp_apply,smul_apply,← smul_el,Dense.map_smul]

lemma sandwich (M) {A B} (ha : p.Stores U A) (hb : p.Stores U B) :
    p.strain U (A*M*B) =
      ((p.act A).quoMap U U ha).comp ((p.strain U M).comp ((p.act B).subMap U U hb)) := by
  ext; simp [strain,p.mul]

/-- Read letters by leakage. -/
def runner : Runner U.obj U.quo where
  read d A := p.strain U (z.run d A)
  legal := by legal

/-- Stability under paddles & all scalars. -/
structure Loaded : Prop where
  paddles (i) : p.Stores U (z.paddle i)
  scalar (a) : (p.wheel.act a).image U ≤ U

variable {p U}

lemma Loaded.wing (h : p.Loaded U) (s r) : p.Stores U (z.wing s r) := by
  obtain ⟨i,e⟩ := z.wing_eq s r
  rw [e]; exact h.paddles i

/-- Runner setup: bit swap identity transferred to leakage maps by `sandwich`. -/
lemma Loaded.rules (h : p.Loaded U) : (p.runner U).Rules z.depth where
  zero A := by
    change p.strain U _ = 0
    obtain ⟨x,e⟩ := z.run_zero A
    rw [← stores_iff,e,Stores,p.scale,Hom.image_comp]
    exact ((p.wheel.act x).image_mono (h.wing false false)).trans (h.scalar x)
  add _ A B := by
    change p.strain U _ = _
    rw [Params.run_add,strain_add]; rfl
  scale _ x A := by
    change p.strain U _ = _
    rw [Params.run_scale,strain_scale]; rfl
  recovery {d} hd := by
    have g s a r : p.Stores U (z.finial d s a r) := by
      obtain ⟨i,e⟩ := z.finial_eq hd s a r
      rw [e]; exact h.paddles i
    refine ⟨(fun b t => (p.act _).subMap U U (g t b true)),
      (fun a s => (p.act _).quoMap U U (g s a false)),?_⟩
    intro a b A
    have eq := congrArg (p.strain U) (z.recovery hd a b A)
    simp only [strain_add,p.sandwich U _ (g ..) (g ..)] at eq
    refine Eq.trans ?_ (Eq.trans eq ?_)
    · ext; simp [twin,runner]
    · split
      · rfl
      · exact strain_zero ..

/-- Dense miracle via `Runner.vanish`: stability under all matrices. -/
theorem Loaded.store_all [Flat X] (h : p.Loaded U) (ready : Runner.Ready G z.depth)
    (M) : p.Stores U M := by
  have r (A) : p.strain U (z.run z.depth A) = 0 := Runner.vanish h.rules ready A
  rw [stores_iff, ← z.flourish_span M]
  simp only [strain_add,p.sandwich U _ (h.wing ..) (h.wing ..),r]
  ext; simp

end Paddle
end OAI.NumberTheory.RankCircuits.Square
