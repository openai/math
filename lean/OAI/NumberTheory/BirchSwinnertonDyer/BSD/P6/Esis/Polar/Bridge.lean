module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Book.Forms
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Facet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Firn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Ribs


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar

open Filter Topology

open Matrix
open scoped ContDiff ComplexConjugate


open Plate
open Complex (I)
open scoped Real

variable {X : Type} [TopologicalSpace X] {B : Scene X}
  {D t : ℕ} [NeZero D] (b : Book D t B)

/-- A space of forms contains normalized edge symbols (axes suffice). -/
def HasSymbols (Ad : Submodule ℚ B.Form) : Prop :=
  ∀ i R, Off (axis D i) R → ∃ α ∈ Ad, ∀ (M : Label D) (x : Plane t), 0 < x.1.im →
    ∃ c, HasFlurry (crystal t (axis D i) R M x.1) c ∧
      b.pull M α x = (c / (2*π*I)^(t+2)) • dzw t x.1

/-- High normalized series. -/
structure Fits (α : B.Form) (c : Tile D → ℚ) : Prop where
  zero : c 0 = 0
  chart (M : Label D) (x : Plane t) : 0 < x.1.im →
    b.pull M α x = ruche t c M x.1 • dzw t x.1

namespace Fits
variable {b} {α β : B.Form} {c d : Tile D → ℚ}

lemma unique (h : Fits b α c) (h' : Fits b β c) : α = β :=
  b.pull_ext fun M x hx => (h.chart M x hx).trans (h'.chart M x hx).symm

lemma nil : Fits b 0 0 :=
  ⟨rfl, fun M _ hx => by simp [ruche_zero t M hx]⟩

lemma add (h : Fits b α c) (h' : Fits b β d) : Fits b (α+β) (c+d) where
  zero := by simp [h.zero,h'.zero]
  chart M x hx := by
    rw [map_add, Pi.add_apply, h.chart M x hx, h'.chart M x hx,
      ruche_add t h.zero h'.zero M hx, add_smul]

lemma smul (h : Fits b α c) (q : ℚ) : Fits b (q • α) (q • c) where
  zero := by simp [h.zero]
  chart M x hx := by
    rw [map_rat_smul, Pi.smul_apply, h.chart M x hx, ruche_smul t h.zero q M hx, smul_assoc]

lemma sub (h : Fits b α c) (h' : Fits b β d) : Fits b (α-β) (c-d) := by
  simpa [sub_eq_add_neg] using h.add (h'.smul (-1))

lemma sum {ι : Type*} {S : Finset ι} {a : ι → B.Form} {C : ι → Tile D → ℚ}
    (h : ∀ i ∈ S, Fits b (a i) (C i)) :
    Fits b (∑ i ∈ S, a i) (∑ i ∈ S, C i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (nil (b := b))
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun _ hm => h _ (by simp [hm]))

lemma pull {P : Tile D} (h : Fits b α (dot P))
    (T : Label D) {f : X → X} (hf : B.Smooth B.toStage f)
    (hT : ∀ M x, 0 < x.1.im → f (b.ch M x) = b.ch (T * M) x) :
    Fits b (B.pull B.toStage f α) (dot (display T P)) where
  zero := by
    apply dot_else
    intro e
    have : P = 0 := (display T).injective (by rw [map_zero, e])
    simpa [this] using h.zero
  chart M x hx := by
    rw [b.pull_relabel hf (hT M) _ hx, h.chart _ _ hx, ruche,ruche]
    have eq : glint M (dot (display T P)) = glint (T*M) (dot P) := by
      ext1; rw [glint_dot,glint_dot,display_mul]
    rw [eq]

end Fits

/-- Pure cusp test: primitive covariant up to constants, with limits. -/
structure Peaks (K : Label D → ℂ → ℂ) : Prop where
  hol (M z) : 0 < z.im → AnalyticAt ℂ (K M) z
  shift (γ : Mob) (M) : ∃ c : ℂ, (∃ n : ℤ, c.re = n) ∧
    ∀ z : ℂ, 0 < z.im → K (tag γ M) (mz γ z) = K M z + c
  top (M) : ∃ c : ℂ, (∃ n : ℤ, c.re = n) ∧
    Tendsto (K M) (comap Complex.im atTop) (𝓝 c)

/-- An integral-degree-one bend creating compact support upon differentiation. -/
structure Crease (F : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ F
  shift (n : ℤ) (x) : F (x+n) = F x + n
  near : ∀ᶠ x in 𝓝 0, F x = 0

/-- Compact representative for the real part of a holomorphic test differential. -/
structure Matches (K : Label D → ℂ → ℂ) (β : B.Form) : Prop extends Peaks K where
  smooth (x) : B.Good β x
  compact : ∃ S, IsCompact S ∧ ∀ x ∉ S, β x = 0
  chart : ∃ F, Crease F ∧ ∀ (M : Label D) (x : Plane t), 0 < x.1.im →
    b.pull M β x = (flat t).df (fun y => F (K M y.1).re) x

/-- Weighted critical series in charts. -/
def Cold (b : Book D 0 B) (θ : B.Form) (c d : Tile D → ℚ) (w : Label D → ℂ) : Prop :=
  ∀ (M : Label D) (x : Plane 0), 0 < x.1.im →
    b.pull M θ x =
      (w M * ice 1 (mount M (polarize 1 c)) x.1 *
             ice 1 (mount M (polarize 1 d)) x.1 / (2*π*I)) • Blade.of (dz 0)

/-! ## Rime -/

structure Frosted (Ad : Submodule ℚ B.Form) (r : B.Form × B.Form) : Prop where
  admissible : r.1 ∈ Ad
  degree : B.Deg t r.2
  smooth : ∀ x, B.Good r.2 x
  real : B.bar r.2 = r.2
  primitive : B.d r.2 = imPart B.toStage r.1
  fresh_α : t = 0 → b.Fresh r.1
  fresh_g : t = 0 → b.Fresh r.2
  accent_α : b.Accent r.1
  accent_g : b.Accent r.2



def rimeSub (Ad : Submodule ℚ B.Form) : Submodule ℚ (B.Form × B.Form) where
  carrier := {r | Frosted b Ad r}
  zero_mem' := by
    exact ⟨Ad.zero_mem, B.deg_zero _, fun _ => B.good_zero, map_zero _, by simp,
      (fun _ => b.fresh_zero), (fun _ => b.fresh_zero), b.accent_zero, b.accent_zero⟩
  add_mem' := by
    rintro r s ⟨ar,dr,sr,rr,pr,fr,gr,ur,vr⟩ ⟨a,d,s',rr',p,f,g,u,v⟩
    exact ⟨Ad.add_mem ar a, dr.add d, fun x => (sr x).add (s' x), by simp [rr,rr'],
      by simp [pr,p], (fun h => (fr h).add (f h)), (fun h => (gr h).add (g h)), ur.add u, vr.add v⟩
  smul_mem' := by
    rintro q r ⟨a,d,s,t',p,f,g,u,v⟩
    refine ⟨Ad.smul_mem q a, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [Prod.smul_snd, Prod.smul_fst, map_rat_smul, p, t']
    all_goals rw [← Rat.cast_smul_eq_qsmul ℂ q]
    · exact d.smul _
    · exact fun x => (s x).smul _
    · exact fun h => (f h).smul _
    · exact fun h => (g h).smul _
    · exact u.smul _
    · exact v.smul _

/-- High form together with a real primitive of its imaginary part,
fresh at t=0 and hyperoctahedral signed. -/
def Rime (Ad : Submodule ℚ B.Form) := ↥(rimeSub b Ad)

variable {b} {Ad : Submodule ℚ B.Form}

namespace Rime

instance : AddCommGroup (Rime b Ad) := inferInstanceAs (AddCommGroup ↥(rimeSub b Ad))

instance : Module ℚ (Rime b Ad) := inferInstanceAs (Module ℚ ↥(rimeSub b Ad))

def α (r : Rime b Ad) := r.val.1

def g (r : Rime b Ad) := r.val.2


def aLinear : Rime b Ad →ₗ[ℚ] B.Form where
  toFun := α
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def gLinear : Rime b Ad →ₗ[ℚ] B.Form where
  toFun := g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[ext]
lemma ext {r s : Rime b Ad} (ha : r.α = s.α) (hg : r.g = s.g) : r = s :=
  Subtype.ext (Prod.ext ha hg)

variable (r : Rime b Ad)

lemma frosted : Frosted b Ad (r.α,r.g) := r.property

lemma admissible : r.α ∈ Ad := r.frosted.admissible

lemma degree : B.Deg t r.g := r.frosted.degree

lemma smooth : ∀ x, B.Good r.g x := r.frosted.smooth

lemma real : B.bar r.g = r.g := r.frosted.real

lemma primitive : B.d r.g = imPart B.toStage r.α := r.frosted.primitive

lemma fresh_α : t = 0 → b.Fresh r.α := r.frosted.fresh_α

lemma fresh_g : t = 0 → b.Fresh r.g := r.frosted.fresh_g

lemma accent_α : b.Accent r.α := r.frosted.accent_α

lemma accent_g : b.Accent r.g := r.frosted.accent_g

variable (r s : Rime b Ad) (q : ℚ)

@[simp] lemma α_zero : (0 : Rime b Ad).α = 0 := rfl
@[simp] lemma g_zero : (0 : Rime b Ad).g = 0 := rfl

@[simp] lemma α_add : (r+s).α = r.α + s.α := rfl
@[simp] lemma g_add : (r+s).g = r.g + s.g := rfl

@[simp] lemma α_smul : (q • r).α = q • r.α := rfl
@[simp] lemma g_smul : (q • r).g = q • r.g := rfl

@[simp] lemma α_sum {ι : Type*} (S : Finset ι) (f : ι → Rime b Ad) :
    (∑ i ∈ S, f i).α = ∑ i ∈ S, (f i).α :=
  map_sum aLinear f S

@[simp] lemma g_sum {ι : Type*} (S : Finset ι) (f : ι → Rime b Ad) :
    (∑ i ∈ S, f i).g = ∑ i ∈ S, (f i).g :=
  map_sum gLinear f S

end Rime

/-- Real period form before testing with β. -/
def pair (r s : Rime b Ad) : B.Form :=
  r.g * rePart B.toStage s.α + ((-1 : ℂ)^(t+1)) • (rePart B.toStage r.α * s.g)

lemma good_pair (r s : Rime b Ad)
    (ha : ∀ α ∈ Ad, ∀ x, B.Good α x) (x) :
    B.Good (pair r s) x :=
  ((r.smooth x).mul (good_rePart (ha _ s.admissible x))).add
    (((good_rePart (ha _ r.admissible x)).mul (s.smooth x)).smul _)

def pairLeft (s : Rime b Ad) : Rime b Ad →ₗ[ℚ] B.Form where
  toFun r := pair r s
  map_add' _ _ := by simp [pair, add_mul]; abel
  map_smul' q r := by
    have e : rePart B.toStage (q • r.α) = q • rePart B.toStage r.α :=
      map_rat_smul _ _ _
    rw [RingHom.id_apply, pair, Rime.g_smul, Rime.α_smul, e, smul_mul_assoc,
      smul_mul_assoc, smul_comm, ← smul_add]
    rfl

lemma pair_weighted {ι : Type*} (S : Finset ι) (w : ι → ℚ) (r : ι → Rime b Ad)
    (s : Rime b Ad) :
    pair (∑ i ∈ S, w i • r i) s = ∑ i ∈ S, w i • pair (r i) s := by
  change pairLeft s _ = ∑ i ∈ S, w i • pairLeft s (r i)
  simp

/-- Deck mean vanishes at this tile for every weight-two distribution.
Only distribution over nonzero centers where the entire fiber is
available at the given level is required. -/
def Apale (P : Tile D) : Prop :=
  ∀ f : Tile D → ℂ,
    (∀ p : ℕ, Nat.Prime p → p ∣ D →
      ∀ R : Tile D, R ≠ 0 → (∃ Q, p • Q = R) →
        ∑ Q with p • Q = R, f Q = f R) →
    ∑ g, f (display (incl D g) P) = 0

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar
