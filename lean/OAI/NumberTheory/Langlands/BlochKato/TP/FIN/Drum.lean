module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Globe
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Chase
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Bridge
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Interpolate

/-!
## Mill prerequisites and passage from Globe to Bridge

Under compactness and the finite-level conditions (`Mill.Ready`),
we have valid Blades; we lift interpolation to L.

A Globe's rules supply the Bridge rules over the Blades at L.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Tower

variable {A : Point} {p : ℕ}

structure Sleek (T : Tower A.R) (p : ℕ) : Prop extends T.Thin p where
  epi : T.Epi

lemma Sleek.prod {S T : Tower A.R} (hs : Sleek S p) (ht : Sleek T p) :
    Sleek (S.prod T) p where
  budget := hs.budget.prod ht.budget
  stone := hs.stone.prod ht.stone
  finite := A.length_prod.trans_ne (ENNReal.add_ne_top.mpr ⟨hs.finite, ht.finite⟩)
  epi := hs.epi.prod ht.epi

lemma thin_pi {ι : Type} [Finite ι] {T : ι → Tower A.R}
    (h : ∀ i, (T i).Thin p) : (pi T).Thin p where
  budget := .pi (fun i => (h i).budget)
  stone := .pi (fun i => (h i).stone)
  finite := by
    cases nonempty_fintype ι
    exact (A.length_pi (fun i => (T i).X 1)).trans_ne
      (ENNReal.sum_ne_top.mpr (fun i _ => (h i).finite))

structure Stop.Tempered (X : Stop A.R) (p : ℕ) : Prop where
  d : (X.D.H 1).Thin p
  h : Sleek (X.H.cycles 0) p
  s : Sleek (X.S.cycles 0) p
  w : Sleek (X.W.cycles 0) p

variable {V E : Type} {x y : E → V} (M : Mill A.R x y)

structure Mill.Ready (p : ℕ) : Prop extends M.Primed where
  v (i) : (M.v i).Tempered p
  t (i) : (M.t i).Tempered p
  a (i) : (M.a i).Tempered p
  b (i) : (M.b i).Tempered p
  w (i) : (M.w i).Tempered p

namespace Mill.Ready

variable {M} (h : M.Ready p)

lemma unrestored (h : M.Ready p) : M.unrestored.Ready p :=
  ⟨h.toPrimed.unrestored, h.v, h.v, h.a, h.b, h.w⟩

include h

lemma sleekF (i) : Sleek (M.F i) p :=
  (h.a i).h.prod ((h.b i).h.prod (h.w i).s)

lemma valid [Finite V] [Finite E] : (M.blade h.t_cart).Valid p where
  A := thin_pi (fun i => (h.v i).w.toThin)
  F := thin_pi (fun i => (h.sleekF i).toThin)
  A_epi := .pi (fun i => (h.v i).w.epi)
  F_epi := .pi (fun i => (h.sleekF i).epi)
  B_budget := .pi (fun i => (h.w i).w.budget)
  B_stone := .pi (fun i => (h.w i).w.stone)
  T := thin_pi (fun i => (h.t i).d)

lemma spanned {b} (hb : M.Frayed p b) : M.Spanned p b := by
  intro i
  obtain ⟨y, k, eq, α, β, e⟩ := hb i
  obtain ⟨l, r, rfl⟩ := interpolate_L
    ((M.aw i).h.cycles 0) ((M.bw i).h.cycles 0)
    ((M.cy i).h.cycles 0) ((M.fa i).h.cycles 0) ((M.fb i).h.cycles 0)
    (h.a i).h.stone (h.b i).h.stone (h.w i).h.stone (h.lift i) p y α β e
  refine ⟨l, r, k, ?_⟩
  rw [eq, map_add, el, er, Hom.comp_L, Hom.comp_L]
  rfl

lemma cut_zero (i) (z) :
    (M.cut h.t_cart i).L p z = 0 ↔
      ∃ a b, ((M.out i).w.cycles 0).L p z =
        ((M.t i).hw.cycles 0).L p a + ((M.t i).sw.cycles 0).L p b := by
  rw [cut, Hom.comp_L, LinearMap.comp_apply, Stop.Cart.bd_L_zero _
    (h.t i).h.stone (h.t i).s.stone (h.t i).w.stone]
  exact exists_congr fun _ => exists_congr fun _ => eq_comm

end Mill.Ready

lemma pi_L {R : Type} [Ring R] {ι : Type} [Finite ι]
    {T : ι → Tower R} {S : Tower R}
    (f : ∀ i, S ⟶t T i) (z : S.L p) (i) :
    piL T p ((Hom.pi f).L p z) i = (f i).L p z := by
  have e : (proj T i).comp (Hom.pi f) = f i := Hom.ext' (fun _ _ => rfl)
  rw [piL_apply, ← e, Hom.comp_L]
  rfl

lemma pi_L_map {R : Type} [Ring R] {ι : Type} [Finite ι]
    {T S : ι → Tower R}
    (f : ∀ i, S i ⟶t T i) (z : (pi S).L p) :
    piL T p ((Hom.pi (fun i => (f i).comp (proj S i))).L p z) =
      fun i => (f i).L p (piL S p z i) := by
  funext i
  rw [pi_L, Hom.comp_L, piL_apply]
  rfl

namespace Mill.Ready

variable {M} (h : M.Ready p)

abbrev hilT (h : M.Ready p) : Hilt A.R := (M.blade h.t_cart).L p

lemma entry (i) (b : (M.B i).L p) :
    (∃ z, (M.sum i).L p z = b) ↔
      ∃ l r k, b = (M.el i).L p l + (M.er i).L p r + (M.ek i).L p k := by
  simp only [sum, Hom.add_L, Hom.comp_L, LinearMap.add_apply, LinearMap.comp_apply]
  constructor
  · rintro ⟨_, rfl⟩; exact ⟨_, _, _, rfl⟩
  · rintro ⟨l, r, k, rfl⟩
    obtain ⟨t, et⟩ := ((M.M i).prodL (M.K i) p).surjective (r, k)
    obtain ⟨z, ez⟩ := ((M.L i).prodL ((M.M i).prod (M.K i)) p).surjective (l, t)
    rw [prodL_apply, Prod.mk.injEq] at et ez
    exact ⟨z, by rw [ez.1, ez.2, et.1, et.2]⟩

lemma range_f [Finite E] (b : (pi M.B).L p) :
    b ∈ LinearMap.range h.hilT.f ↔ M.Spanned p (piL M.B p b) := by
  have eq (z) : piL M.B p (h.hilT.f z) =
      fun i => (M.sum i).L p (piL M.F p z i) :=
    pi_L_map _ _
  constructor
  · rintro ⟨z, rfl⟩
    rw [eq]
    intro i
    exact (entry _ _).mp ⟨_, rfl⟩
  · intro sp
    choose t et using fun i => (entry i _).mpr (sp i)
    obtain ⟨z, rfl⟩ := (piL M.F p).surjective t
    refine ⟨z, (piL M.B p).injective ((eq z).trans (funext et))⟩

lemma kernel [Finite V] (a : (pi M.A).L p) :
    h.hilT.o a = 0 ↔ M.Splits p (piL M.A p a) := by
  have eq : piL M.T p (h.hilT.o a) =
      fun i => (M.cut h.t_cart i).L p (piL M.A p a i) :=
    pi_L_map _ _
  rw [← (piL M.T p).injective.eq_iff, eq, map_zero, funext_iff]
  exact forall_congr' fun i => h.cut_zero i _

lemma diff [Finite V] [Finite E] (a : (pi M.A).L p) (i) :
    piL M.B p (h.hilT.d a) i =
      (M.evy i).L p (piL M.A p a (y i)) - (M.evx i).L p (piL M.A p a (x i)) := by
  refine (pi_L (fun j => (M.evy j).comp (proj _ _) - (M.evx j).comp (proj _ _)) a i).trans ?_
  rw [Hom.sub_L, Hom.comp_L, Hom.comp_L, piL_apply]
  rfl

end Mill.Ready

namespace Globe

variable [Finite V] [Finite E] {X : Ob A.R}
variable {M} (h : M.Ready p)

@[instance_reducible]
def bridge (G : Globe M p X) : Bridge h.hilT where
  P := G.P
  Q := G.Q
  d := G.d
  read := G.read
  obs := G.obs
  a := G.a ∘ₗ (piL M.A p).toLinearMap
  b := G.b ∘ₗ (piL M.B p).toLinearMap
  T := G.T
  μ := G.μ
  flash := G.flash
  E := X
  nom := G.nom
  paper := G.paper

variable {G : Globe M p X}

lemma Rules.settled (g : G.Rules) : (G.bridge h).Settled :=
  ⟨g.send, g.period, g.solve, g.rigid⟩

lemma Rules.bridge (g : G.Rules) : (G.bridge h).Rules where
  exam := g.exam
  joint := g.joint
  cover y := by
    obtain ⟨a, ha⟩ := g.cover y
    obtain ⟨a, rfl⟩ := (piL M.A p).surjective a
    exact ⟨a, ha⟩
  zero a ha := (h.kernel _).mpr (g.zero _ ha)
  move a := g.move _ _ (h.diff a)
  ample f := g.ample _ ((h.range_f _).mp ⟨_, rfl⟩)

lemma Strict.bridge (g : G.Strict) : (G.bridge h).Strict where
  toRules := g.toRules.bridge h
  reflect _ ha := g.reflect _ ((h.kernel _).mp ha)
  lift _ hb := (h.range_f _).mpr (h.spanned (g.lift _ hb))

lemma Reflection.result {r : X → Prop} (g : G.Reflection r) :
    ∃ f : X →ₗ[A.R] h.hilT.T, h.hilT.K ≤ LinearMap.range f ∧ ∀ x, r x → f x = 0 := by
  have rules := g.toRules.bridge h
  refine ⟨rules.proj, rules.le_range (g.toRules.settled h), fun x rx => ?_⟩
  exact (h.kernel _).mpr (g.image x _ rx (rules.rep_ok x))

lemma Strict.result (g : G.Strict) :
    ∃ f : X →ₗ[A.R] h.hilT.T, Function.Injective f ∧ LinearMap.range f = h.hilT.K :=
  ⟨(g.bridge h).toRules.proj, (g.bridge h).injective (g.toRules.settled h),
    (g.bridge h).range (g.toRules.settled h)⟩

end Globe

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
