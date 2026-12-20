module

public import OAI.NumberTheory.BSD.C11.E.Init.Strike
public import OAI.NumberTheory.BSD.C11.E.Init.Extendible
public import OAI.NumberTheory.BSD.C11.D.Display.Lines
import OAI.NumberTheory.BSD.Cat.Mat.Scalars

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj D AuxGeom
open AG (Line)
open scoped AuxFast

variable {C : Stage} {X : C.Obj} {P S : Type}

@[expose, implicit_reducible]
def Gauge.strikeRow (G : Gauge X (Fin 2)) (t : Fin 2 → Tors)
    (w : Fin 2 → ℤ) (H : Line M.sp) : Row Tors X where
  W := G.F.on (testVB t w H)
  eval := G.read t w H

namespace Gardening
open Branch

open Classical

structure Rotor (P S : Type) (n : ℕ) [NeZero n] where
  y : Site P S × Tags n → Set2
  a : Set2 → Site P S → Matrix (Tags n) (Tags n) Kalg
  unit t x : IsUnit (a t x)
  b : Set2 → Tags n → P → Tors

variable {n : ℕ} [NeZero n]

namespace Rotor
variable (r : Rotor P S n)

@[expose]
def orbit (z : Set2) (w : Fin 2 → ℤ) (s : Tors) : Tags n :=
  tag (walk z w s)

/-- Compatibility along one lift of a test. The deck-shift is the wing
step plus an initial offset. The matrix coefficient along the lift sends
the site's scalar sections into the wing code (up to the same offset and
a scalar multiplier common to all sites). -/
structure Link (K : Code Kalg (Site P S) Tors) (x : P → ℤ)
    (t : Set2) (w : Fin 2 → ℤ) (H : Line M.sp)
    (z : Set2) (B : P → Tors) (c : Tors → Kalg) : Prop where
  step (s) : stepBy x s = B + r.b (walk t w (n • s)) (orbit z w s)
  unit (s) : IsUnit (c s)
  fiber (p j) :
    let q := Site.move B p
    ∀ f ∈ Γ (pair (track t w) (.const ((pow _).pt (r.y (q, j)))) + H),
      (fun s => c s * (r.a (walk t w (n • s)) q (orbit z w s) j * f (n • s))) ∈ K p

/-- The rotor respects tests, with direction transformed by `x`. -/
@[expose]
def Connects (L : Lines P S) (x : (Fin 2 → ℤ) → P → ℤ) : Prop :=
  ∀ t w H d, Deg H d → ∃ ν : Tors,
    ∀ z, n • z = t →
      ∃ B c, r.Link (L.code (x w) ((n : ℤ) ^ 2 * d, ν)) (x w) t w H z B c

variable {g : Display X P S} {h : Grid Kalg (Site P S × Tags n) X} (R : Rail g h)

@[expose]
def family : SiteEval X (Fin 2) (Site P S × Tags n) where
  g := h
  y := r.y
  u t := R.gauge (r.a t) (r.unit t) (r.b t)

/-- If the rail and grids are supported in a larger display, so is the family. -/
lemma supported {P' S' : Type} (d : Display X P' S') (q : Site P' S' → Site P S × Tags n)
    (ha : ∀ a, h.act a = d.ρ (a ∘ q))
    (hs : ∀ A : Subring X.End, d.Lands (· ∈ A) → g.Lands (· ∈ A) ∧ ∀ i j, R.e i j ∈ A) :
    (r.family R).Supported d q where
  act := ha
  gauge A hd t := R.gauge_mem (r.a t) (r.unit t) (r.b t) A (hs A hd).2 (hs A hd).1

variable {r} {K : Code Kalg (Site P S) Tors} {x : P → ℤ}
  {t : Set2} {w : Fin 2 → ℤ} {H : Line M.sp}
  {z : Set2} {B : P → Tors} {c : Tors → Kalg}

private lemma vec_sum (L : AddSubgroup (Tors → X)) {I : Type} [Fintype I]
    {f : I → Tors → X} (h : ∀ i, f i ∈ L)
    {p : Tors → X} (e : ∀ s, p s = ∑ i, f i s) :
    p ∈ L := by
  rw [show p = ∑ i, f i from funext fun s => by rw [e, Finset.sum_apply]]
  exact sum_mem fun i _ => h i

private lemma pure_column (ℓ : r.Link K x t w H z B c)
    (f : Tors → Site P S × Tags n → Kalg)
    (hf : ∀ p, (fun s => f s p) ∈ Γ (pair (track t w) (.const ((pow _).pt (r.y p))) + H))
    (v : X) (k : Tags n) :
    (fun s => g.scal.map X (c s) (g.shift (stepBy x s) (R.e k (orbit z w s)
      (((r.family R).u (walk t w (n • s))).hom (h.act (f (n • s)) v))))) ∈ g.grid.vec K := by
  let F (s j p) := r.a (walk t w (n • s)) p (orbit z w s) j * f (n • s) (p, j)
  let col (j : Tags n) : K.Sec := fun p =>
    ⟨fun s => c s * F s j (Site.move B p), ℓ.fiber p j _ (hf _)⟩
  refine vec_sum _ (fun j => g.grid.column_mem K (col j) (g.shift B (R.e k j v)))
    (fun s => ?_)
  have he := R.row_gauge (r.a (walk t w (n • s))) (r.unit _) (r.b (walk t w (n • s)))
    (f (n • s)) k (orbit z w s)
  rw [ℓ.step, g.shift_add, Hom.mul_apply]
  refine (congrArg (g.scal.map X (c s)) (congrArg (g.shift B)
    (DFunLike.congr_fun he v))).trans ?_
  rw [Hom.sum_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Hom.mul_apply, Display.shift_act, ← g.constant, ← Hom.mul_apply, ← map_mul]
  rfl

variable {G : Gauge X (Fin 2)}

private lemma read_column (ℓ : r.Link K x t w H z B c)
    (hG : (r.family R).Realize G) {d : ℤ} (hH : Deg H d) (hd : 0 < d)
    (v : G.F.on (testVB t w H)) (k : Tags n) :
    (fun s => g.scal.map X (c s) (g.shift (stepBy x s) (R.e k (orbit z w s)
      (G.read t w H (n • s) v)))) ∈ g.grid.vec K := by
  obtain ⟨m, f, u, hf, hu⟩ := hG.read t w H d hd hH.deg' v
  refine vec_sum _ (fun i => pure_column R ℓ (f i) (hf i) (u i) k) (fun s => ?_)
  rw [← map_sum, ← map_sum, ← map_sum, ← map_sum]
  rw [← ((r.family R).u (walk t w (n • s))).apply_symm_apply (G.read t w H (n • s) v), hu]
  rfl

variable {R}

private lemma map_row (hG : (r.family R).Realize G)
    (ℓ : r.Link K x t w H z B c) {d : ℤ} (hH : Deg H d) (hd : 0 < d) :
    ∃ f : C.copies (Tags n) (G.F.on (testVB t w H)) ⟶ₒ (g.render K (stepBy x)).W,
      ∀ s v (A : X.Cut),
        (g.render K (stepBy x)).eval s (f v) ∈ A ↔
          ∑ k, R.e k (orbit z w s) (G.read t w H (n • s) (v k)) ∈ A := by
  let e (s : Tors) : C.copies (Tags n) (G.F.on (testVB t w H)) ⟶ₒ X :=
    ∑ k, R.e k (orbit z w s) ∘ₒ G.read t w H (n • s) ∘ₒ eval _ k
  have he s v : e s v = ∑ k, R.e k (orbit z w s) (G.read t w H (n • s) (v k)) :=
    Hom.sum_apply ..
  let a s := g.scal.map X (c s) ∘ₒ g.shift (stepBy x s) ∘ₒ e s
  have ha v : (fun s => a s v) ∈ g.grid.vec K :=
    vec_sum _ (fun k => read_column R ℓ hG hH hd (v k) k) (fun s => by
      rw [← map_sum, ← map_sum, ← he]; rfl)
  refine ⟨⟨fun v => ⟨_, ha v⟩, g.grid.isHom K (fun s => (a s).ok)⟩, ?_⟩
  intro s v A
  change g.shift (-stepBy x s) (g.scal.map X (c s) (g.shift (stepBy x s) (e s v))) ∈ A ↔ _
  rw [g.scal.comm_apply, ← Hom.mul_apply (g.shift _), g.shift_neg_mul, Hom.one_apply, ← he]
  refine ⟨fun hv => ?_, g.scal.map_mem _⟩
  have := g.scal.map_mem (c s)⁻¹ hv
  rwa [← Hom.mul_apply, ← map_mul, inv_mul_cancel₀ (ℓ.unit s).ne_zero, map_one,
    Hom.one_apply] at this

lemma Connects.strike [C.Full]
    {L : Lines P S} {x : (Fin 2 → ℤ) → P → ℤ}
    (hl : r.Connects L x) (hG : (r.family R).Realize G)
    {t w H d} (hw : Prim w) (hH : Deg H d) (hd : 0 < d)
    {A B : X.Cut} (ha : R.Keeps A) (hb : R.Keeps B) (hab : A ≤ B) (D : Finset Tors) :
    ∃ Q : Finset Tors, Q.card = n ^ 2 * D.card ∧ ∃ ν : Tors,
      (n : ℝ) ^ 2 * (G.strikeRow t w H).strike A B D ≤
        (g.row L (x w) ((n : ℤ) ^ 2 * d, ν)).strike A B Q := by
  obtain ⟨ν, hν⟩ := hl t w H d hH
  have hs : Sends R.toPanel (G.strikeRow t w H)
      (g.row L (x w) ((n : ℤ) ^ 2 * d, ν)) t w := by
    intro z hz
    obtain ⟨_, _, ℓ⟩ := hν z hz
    exact map_row hG ℓ hH hd
  obtain ⟨Q, hc, hQ⟩ := Branch.strike hw hs ha hb hab D
  exact ⟨Q, hc, ν, hQ⟩

end Rotor
end Gardening
end OAI.NumberTheory.BSD.C11
