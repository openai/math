module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Extraction.Frame

/-!
# Good codes and frames in short exact sequences

Good codes are closed under extensions respecting the corner laws.
Frame choices on the ends can be glued, yielding a short exact sequence on tuples.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
open Function Module

variable {k : Type} [Field k]

namespace Code
open Setup

variable {d : ℕ} {q : Setup d} {A D E : Code k d} {r : ℕ}


section
variable {X Y Z : Type} [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
    {f : X →ₗ[k] Y} {g : Y →ₗ[k] Z}

def RightExact (f : X →ₗ[k] Y) (g : Y →ₗ[k] Z) : Prop :=
  Surjective g ∧ LinearMap.ker g = LinearMap.range f

theorem RightExact.dim [Module.Finite k Y] (h : RightExact f g) :
    finrank k Y = finrank k (LinearMap.range f) + finrank k Z := by
  rw [← g.finrank_range_add_finrank_ker, h.2, LinearMap.range_eq_top.mpr h.1,
    finrank_top, add_comm]

theorem RightExact.short [Module.Finite k X] [Module.Finite k Y] (h : RightExact f g)
    (dim : finrank k Y = finrank k X + finrank k Z) :
    Short f g := by
  refine ⟨?_, h⟩
  rw [← LinearMap.ker_eq_bot]
  apply Submodule.finrank_eq_zero.mp
  have := h.dim; have := f.finrank_range_add_finrank_ker
  omega

theorem Short.ex (h : Short f g) : Exact f g :=
  fun y => show y ∈ LinearMap.ker g ↔ y ∈ LinearMap.range f from by rw [h.2.2]

theorem Short.finite [Module.Finite k X] [Module.Finite k Z] (h : Short f g) :
    Module.Finite k Y :=
  Module.Finite.of_exact h.ex h.2.1

theorem Short.dim [Module.Finite k X] [Module.Finite k Z] (h : Short f g) :
    finrank k Y = finrank k X + finrank k Z := by
  have := h.finite
  rw [RightExact.dim h.2, LinearMap.finrank_range_of_inj h.1]

theorem Short.lift_mod (h : Short f g) (U : Submodule k Y) (y : Y) (hy : g y ∈ U.map g) :
    ∃ x, y - f x ∈ U := by
  obtain ⟨u, hu, e⟩ := hy
  obtain ⟨x, hx⟩ := (h.ex (y-u)).mp (by rw [map_sub, e, sub_self])
  exact ⟨x, by simpa [hx]⟩
end

structure ExactRows (f : A.Hom D) (g : D.Hom E) : Prop where
  s : Short f.s g.s
  cor (i) : Short (f.cor i).f (g.cor i).f

namespace ExactRows

variable {f : A.Hom D} {g : D.Hom E} (h : ExactRows f g)
include h

theorem right (i n) :
    RightExact ((f.cor i).sq n) ((g.cor i).sq n) := by
  constructor
  · intro v
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ v
    obtain ⟨v, rfl⟩ := (h.cor i).2.1 v
    exact ⟨(D.corner i).square n v, rfl⟩
  apply le_antisymm
  · intro v hv
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ v
    obtain ⟨u, hu⟩ := (h.cor i).lift_mod ((D.corner i).tail n) v (by
      rw [(g.cor i).tail_map_eq (h.cor i).2.1]
      exact (Corner.square_zero n _).mp hv)
    exact ⟨(A.corner i).square n u, ((Submodule.Quotient.eq _).mpr hu).symm⟩
  · rintro _ ⟨v, rfl⟩
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ v
    change (E.corner i).square n ((g.cor i).f ((f.cor i).f v)) = 0
    rw [((h.cor i).ex _).mpr ⟨v, rfl⟩, map_zero]

variable {t : ℕ} (ha : A.Good q r) (he : E.Good q t)
include ha

/-- Lift a section with prescribed samples using corrections from the first term. -/
theorem correct {l} (al : q.Allowed l) (v : ∀ i, D.J i) (s)
    (hs : ∀ i, E.ev i s - (g.cor i).f (v i) ∈ (E.corner i).stair (l i)) :
    ∃ w, g.s w = s ∧ ∀ i, D.ev i w - v i ∈ (D.corner i).stair (l i) := by
  obtain ⟨w, rfl⟩ := h.s.2.1 s
  choose u hu using fun i =>
    (h.cor i).lift_mod ((D.corner i).stair (l i)) (D.ev i w - v i) (by
      rw [(g.cor i).stair_map_eq (h.cor i).2.1, map_sub, g.ev]; exact hs i)
  obtain ⟨z, hz⟩ := ha.lifts _ al u
  refine ⟨w - f.s z, by rw [map_sub, (h.s.ex _).mpr ⟨z, rfl⟩, sub_zero], fun i => ?_⟩
  have hz' := (f.cor i).stair _ (hz i)
  rw [map_sub, f.ev] at hz'
  rw [map_sub, sub_right_comm]
  simpa only [sub_sub_sub_cancel_right] using Submodule.sub_mem _ (hu i) hz'

theorem strips (s) : Surjective (g.strips q s) := by
  intro v
  choose w ew hw using fun a =>
    h.correct ha (q.allowed s a) (fun _ => 0) (v a) (fun i => by
      simpa using blank_iff.mp (v a).2 i)
  refine ⟨fun a => ⟨w a, blank_iff.mpr (fun i => by simpa using hw a i)⟩,
    funext fun a => Subtype.ext (ew a)⟩

include he

theorem good (laws : D.Laws q) : D.Good q (r+t) := by
  have := ha.finite
  have := he.finite
  refine { laws := laws, finite := h.s.finite, corner := ?_, dim := ?_, lifts := ?_ }
  · intro i
    have := (ha.corner i).finite
    have := (he.corner i).finite
    have := (h.cor i).finite
    refine ⟨inferInstance, ?_, Corner.generators_iff.mpr ?_⟩
    · rw [(h.cor i).dim, (ha.corner i).dim, (he.corner i).dim, add_mul, add_mul]
    rw [(h.right i 1).dim, (he.full i).head.1, ← (ha.full i).head.1]
    exact Nat.add_le_add_right (LinearMap.finrank_range_le _) _
  · rw [h.s.dim, add_mul]
    exact Nat.add_le_add ha.dim he.dim
  · intro l al v
    obtain ⟨s, hs⟩ := he.lifts l al (fun i => (g.cor i).f (v i))
    obtain ⟨w, _, hw⟩ := h.correct ha al v s hs
    exact ⟨w, hw⟩

theorem sq (hd : D.Good q (r+t)) (i) :
    Short (f.sq q i) (g.sq q i) := by
  have := (ha.corner i).finite
  have := (hd.corner i).finite
  exact (h.right i q.P).short (by rw [hd.sq_dim, ha.sq_dim, he.sq_dim, add_mul])

theorem frame (hd : D.Good q (r+t)) (F : A.Frame q) (G : E.Frame q) :
    ∃ H : D.Frame q, f.Preserves F H ∧ g.Preserves H G := by
  choose l hl using fun s =>
    (g.strips q s).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (h.strips ha s))
  let p := fun s =>
    (f.strips q s ∘ₗ (F.U s).subtype).coprod (l s ∘ₗ (G.U s).subtype)
  have eLeft s x : p s (x, 0) = f.strips q s x := by simp [p]
  have eRight s x y : g.strips q s (p s (x, y)) = y := by
    change g.strips q s (f.strips q s x + l s y) = _
    rw [map_add, show g.strips q s (f.strips q s x) = 0 from funext fun a =>
      Subtype.ext ((h.s.ex _).mpr ⟨_, rfl⟩), zero_add]
    exact LinearMap.congr_fun (hl s) y
  have bij s i (w : q.weight s i = 0) : Bijective (D.query q s i ∘ₗ p s) := by
    have inj : Injective (D.query q s i ∘ₗ p s) := by
      apply (injective_iff_map_eq_zero _).mpr
      rintro ⟨x,y⟩ e
      rw [LinearMap.comp_apply] at e
      have ey := congrArg (g.sq q i) e
      rw [g.query, eRight, map_zero] at ey
      obtain rfl : y = 0 := (map_eq_zero_iff _ (G.bij s i w).1).mp ey
      rw [eLeft, ← f.query, map_eq_zero_iff _ (h.sq ha he hd i).1] at e
      obtain rfl : x = 0 := (map_eq_zero_iff _ (F.bij s i w).1).mp e
      rfl
    have := ha.finite
    have := he.finite
    have := (hd.corner i).finite
    refine ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp inj⟩
    rw [finrank_prod, (F.root s).finrank_eq, (G.root s).finrank_eq,
      ha.sq_dim, he.sq_dim, hd.sq_dim, add_mul]
  refine ⟨⟨⟨_, hd⟩, fun s => LinearMap.range (p s), fun s i w => raw _ (bij s i w)⟩,
    fun s v hv => ⟨_, eLeft s ⟨v, hv⟩⟩, ?_⟩
  rintro s _ ⟨⟨x,y⟩, rfl⟩
  rw [eRight]
  exact y.2

end ExactRows

theorem Ext.good {t : ℕ} (ha : A.Good q r) (he : E.Good q t)
    (ext : A.Ext D E) (laws : D.Laws q) : D.Good q (r+t) := by
  obtain ⟨_, _, hs, hc⟩ := ext
  exact (ExactRows.mk hs hc).good ha he laws

theorem Ext.frame (F : A.Frame q) (G : E.Frame q)
    (ext : A.Ext D E) (laws : D.Laws q) :
    ∃ H : D.Frame q, F.tuple.SES H.tuple G.tuple := by
  obtain ⟨f, g, hs, hc⟩ := ext
  have h : ExactRows f g := ⟨hs,hc⟩
  obtain ⟨_, ha⟩ := F.has
  obtain ⟨_, he⟩ := G.has
  have hd := h.good ha he laws
  obtain ⟨H, hf, hg⟩ := h.frame ha he hd F G
  exact ⟨H, _, _, hf.op, hg.op, h.sq ha he hd q.root⟩

end Code
end OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
