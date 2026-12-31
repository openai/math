module

public import OAI.NumberTheory.Langlands.BlochKato.TP.LiftChain

/-! A two-term octave of participants in the propagation chase. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Function
open scoped DC Tower LiftChain

namespace Octave
variable {R : Type} [Ring R] (p : ℕ)
variable (X : LiftChain R) {Y Z : LiftChain R}

def start : X.cycles 0 ⟶t X.part 0 where
  f _ := Submodule.inclusion inf_le_left
  down_f _ _ := rfl

def step : X.part 0 ⟶t X.cycles 1 where
  f n := (X.X n).d.restrict fun _ hx => DC.mem_cycles.mpr
    ⟨((X.X n).dp 0 _).symm.trans (congrArg _ hx), (X.X n).dd _⟩
  down_f h _ := Subtype.ext ((X.down h).d_f _).symm

lemma start_inj (n) : Injective ((start X).f n) :=
  Submodule.inclusion_injective inf_le_left

lemma exact₀ (n) : Exact ((start X).f n) ((step X).f n) := by
  intro x
  constructor
  · intro h
    exact ⟨⟨x.1,DC.mem_cycles.mpr ⟨x.2,congrArg Subtype.val h⟩⟩,rfl⟩
  · rintro ⟨y,rfl⟩
    exact Subtype.ext (DC.mem_cycles.mp y.2).2

lemma exact₁ (n) : Exact ((step X).f n) ((X.mkH 1).f n) := by
  intro x
  rw [show (X.mkH 1).f n = (X.X n).mkH 1 from rfl,
      DC.mkH_eq_zero, DC.mem_boundaries]
  constructor

  · rintro ⟨y,h⟩
    refine ⟨⟨(X.X n).p 0 y,(X.X n).pp_self ..⟩,Subtype.ext ?_⟩
    change (X.X n).d ((X.X n).p 0 y) = _
    rw [DC.dp, h]
    exact (DC.mem_cycles.mp x.2).1
  · rintro ⟨y,rfl⟩; exact ⟨y.1,rfl⟩

def G : Ob R := (X.cycles 0).L p
def P : Ob R := (X.part 0).L p
def C : Ob R := (X.cycles 1).L p
def H : Ob R := (X.H 1).L p

def inc : G p X →ₗ[R] P p X := (start X).L p
def d : P p X →ₗ[R] C p X := (step X).L p
def cls : C p X →ₗ[R] H p X := (X.mkH 1).L p

variable {X}
def gg (f : X ⟶l Y) : G p X →ₗ[R] G p Y := (f.cycles 0).L p
def pp (f : X ⟶l Y) : P p X →ₗ[R] P p Y := (f.part 0).L p
def cc (f : X ⟶l Y) : C p X →ₗ[R] C p Y := (f.cycles 1).L p
def hh (f : X ⟶l Y) : H p X →ₗ[R] H p Y := (f.H 1).L p

lemma pp_comp (f : Y ⟶l Z) (g : X ⟶l Y) (x) :
    pp p (f.comp g) x = pp p f (pp p g x) := by
  exact DFunLike.congr_fun ((f.part 0).comp_L p (g.part 0)) x


lemma pp_id (x) : pp p (LiftChain.id X) x = x :=
  DFunLike.congr_fun (Tower.Hom.id_L ..) x

lemma cc_comp (f : Y ⟶l Z) (g : X ⟶l Y) (x) :
    cc p (f.comp g) x = cc p f (cc p g x) :=
  DFunLike.congr_fun ((f.cycles 1).comp_L p (g.cycles 1)) x

lemma pass {A B D E : Tower R} (a : A ⟶t B) (b : A ⟶t D) (c : B ⟶t E) (e : D ⟶t E)
    (h : ∀ n x, c.f n (a.f n x) = e.f n (b.f n x)) (x) :
    c.L p (a.L p x) = e.L p (b.L p x) := by
  have eq : c.comp a = e.comp b := by ext; exact h ..
  rw [← LinearMap.comp_apply, ← c.comp_L, eq, e.comp_L, LinearMap.comp_apply]

lemma inc_gg (f : X ⟶l Y) (x) : inc p Y (gg p f x) = pp p f (inc p X x) :=
  pass p (f.cycles 0) (start X) (start Y) (f.part 0) (fun _ _ => rfl) x

lemma d_pp (f : X ⟶l Y) (x) : d p Y (pp p f x) = cc p f (d p X x) :=
  pass p (f.part 0) (step X) (step Y) (f.cycles 1)
    (fun _ _ => Subtype.ext ((f.f _).d_f _)) x


lemma cls_cc (f : X ⟶l Y) (x) : cls p Y (cc p f x) = hh p f (cls p X x) :=
  pass p (f.cycles 1) (X.mkH 1) (Y.mkH 1) (f.H 1)
    (fun _ _ => ((f.f _).H_mkH ..).symm) x

lemma pp_inj (f : X ⟶l Y) (h : ∀ n, Injective (f.f n).f) : Injective (pp p f) :=
  (f.part 0).L_injective p fun _ _ _ e => Subtype.ext (h _ (congrArg Subtype.val e))

lemma cc_inj (f : X ⟶l Y) (h : ∀ n, Injective (f.f n).f) : Injective (cc p f) :=
  (f.cycles 1).L_injective p fun _ _ _ e => Subtype.ext (h _ (congrArg Subtype.val e))

variable (X)
lemma inc_inj : Injective (inc p X) :=
  (start X).L_injective p (start_inj X)

lemma exact_start : Exact (inc p X) (d p X) :=
  (start X).L_left_exact p (step X) (start_inj X) (exact₀ X)


lemma cls_surj (h : X.Flat p) : Surjective (cls p X) :=
  Ob.Lmap_surjective p fun x => Tower.lim_exact_of_epi (step X) (X.mkH 1)
    (h.part_flat 0).epi (exact₁ X) x (fun n => (X.X n).mkH_surjective 1 _)

lemma d_surj (h : (X.cycles 0).Epi) (v : ∀ n, (X.X n).Van 1) : Surjective (d p X) :=
  Ob.Lmap_surjective p fun x => Tower.lim_exact_of_epi (start X) (step X)
    h (exact₀ X) x (fun n => (exact₁ X n _).mp ((v n).elim ..))

structure Low : Prop where
  inj : Injective (d p X)
  exact : Exact (d p X) (cls p X)

lemma low (v : ∀ n (x : (X.cycles 0).X n), x = 0) : Low p X := by
  have i (n) : Injective ((step X).f n) := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    obtain ⟨y,rfl⟩ := (exact₀ X n x).mp hx
    rw [v n y, map_zero]
  exact ⟨(step X).L_injective p i,(step X).L_left_exact p (X.mkH 1) i (exact₁ X)⟩


variable {X}

lemma pp_exact (f : X ⟶l Y) (g : Y ⟶l Z)
    (h : ∀ n, DC.Short (f.f n) (g.f n)) : Exact (pp p f) (pp p g) :=
  (f.part 0).L_left_exact p (g.part 0) (fun n => ((h n).part 0).inj)
    (fun n => ((h n).part 0).ex)

end Octave


end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
